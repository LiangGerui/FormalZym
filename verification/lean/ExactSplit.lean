/-
  ExactSplit.lean  |  Lean 4.12.0, standard library only
  Run: lean ExactSplit.lean

  独立的确定性算术证明。n 是校准样本量，α = p/q，约定 0 < p < q。
  k = ceil((n+1)(1-α)) 从 1 开始编号；只在 1 ≤ k ≤ n 时有样本秩。
  这里的“有限秩”仅指样本下标可用，不代表分数有限、列表已排序或统计覆盖率达标。
  lookupRank 按传入顺序取值；若要把它解释为分位数，须预先排序。
  某些定理只需 p < q，即对 p = 0 也成立。定义在无效输入上的行为不作承诺。

  Scope: exact rank arithmetic, list indexing and deterministic interval inclusion.
  Not a proof of exchangeability, marginal or conditional coverage, floating-point
  rounding, input validity, sorting, or correspondence with external software.
-/

import Std

set_option autoImplicit false

namespace ExactSplit

/-- Integer ceiling of a/d when d is positive. -/
def ceilDiv (a d : Nat) : Nat := (a + d - 1) / d

/-- The defining upper-cut property of a ceiling; no rounding assumptions. -/
theorem ceilDiv_le_iff {a d k : Nat} (hd : 0 < d) :
    ceilDiv a d ≤ k ↔ a ≤ k * d := by
  unfold ceilDiv
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul]
  change (a + d - 1) + 1 ≤ k * d + d ↔ a ≤ k * d
  rw [Nat.sub_add_cancel (Nat.add_pos_right a hd), Nat.add_le_add_iff_right]

/-- One-based k = ceil ((n+1)(1-p/q)); theorems assume p < q. -/
def rank (n p q : Nat) : Nat := ceilDiv ((n + 1) * (q - p)) q

theorem rank_pos {n p q : Nat} (hpq : p < q) : 0 < rank n p q := by
  apply Nat.lt_of_not_le
  intro h
  have h₀ := (ceilDiv_le_iff (a := (n + 1) * (q - p)) (k := 0)
    (Nat.zero_lt_of_lt hpq)).mp h
  rw [Nat.zero_mul] at h₀
  exact Nat.not_le.mpr (Nat.mul_pos (Nat.succ_pos n) (Nat.sub_pos_of_lt hpq)) h₀

theorem rank_le_succ {n p q : Nat} (hpq : p < q) : rank n p q ≤ n + 1 := by
  unfold rank
  exact (ceilDiv_le_iff (Nat.zero_lt_of_lt hpq)).mpr
    (Nat.mul_le_mul_left (n + 1) (Nat.sub_le q p))

theorem rank_le_iff {n p q : Nat} (hpq : p < q) :
    rank n p q ≤ n ↔ q ≤ (n + 1) * p := by
  have hsum : (n + 1) * (q - p) + (n + 1) * p = n * q + q := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hpq)]
    exact Nat.succ_mul n q
  unfold rank
  rw [ceilDiv_le_iff (Nat.zero_lt_of_lt hpq),
      ← Nat.add_le_add_iff_right (n := (n + 1) * p), hsum,
      Nat.add_le_add_iff_left]

theorem rank_eq_succ_iff {n p q : Nat} (hpq : p < q) :
    rank n p q = n + 1 ↔ (n + 1) * p < q := by
  rw [← Nat.not_le, ← rank_le_iff hpq, Nat.not_le]
  constructor
  · intro h
    rw [h]
    exact Nat.lt_succ_self n
  · intro h
    exact Nat.le_antisymm (rank_le_succ hpq) h

/-- Exact, tight integer bracket for the ceiling, not a continuous approximation. -/
theorem rank_bracket {n p q : Nat} (hpq : p < q) :
    (rank n p q - 1) * q < (n + 1) * (q - p) ∧
    (n + 1) * (q - p) ≤ rank n p q * q := by
  have hq := Nat.zero_lt_of_lt hpq
  constructor
  · apply Nat.lt_of_not_le
    intro h
    exact (Nat.not_le.mpr (Nat.sub_lt (rank_pos hpq) (Nat.succ_pos 0)))
      ((ceilDiv_le_iff hq).mpr h)
  · exact (ceilDiv_le_iff hq).mp (Nat.le_refl (rank n p q))

/-- The one-based rank lies in the observed range if and only if p/q ≥ 1/(n+1). -/
theorem finite_iff_cross {n p q : Nat} (hpq : p < q) :
    (1 ≤ rank n p q ∧ rank n p q ≤ n) ↔ q ≤ (n + 1) * p :=
  ⟨fun h => (rank_le_iff hpq).mp h.2,
   fun h => ⟨rank_pos hpq, (rank_le_iff hpq).mpr h⟩⟩

/-- Least admissible calibration size for 0 < p/q < 1. -/
def minSize (p q : Nat) : Nat := ceilDiv q p - 1

theorem finite_rank_iff {n p q : Nat} (hp : 0 < p) (hpq : p < q) :
    (1 ≤ rank n p q ∧ rank n p q ≤ n) ↔ minSize p q ≤ n := by
  unfold minSize
  rw [Nat.sub_le_iff_le_add, ceilDiv_le_iff hp]
  exact finite_iff_cross hpq

/-- Right at the minimum calibration size, k is the last valid one-based index.
    For every smaller n the nominal k is n+1. -/
theorem sharp_boundary {p q : Nat} (hp : 0 < p) (hpq : p < q) :
    rank (minSize p q) p q = minSize p q ∧
    ∀ n, n < minSize p q → rank n p q = n + 1 := by
  let m := minSize p q
  have hceil : 0 < ceilDiv q p := by
    apply Nat.lt_of_not_le
    intro h
    have hq := (ceilDiv_le_iff hp).mp h
    rw [Nat.zero_mul] at hq
    exact (Nat.not_le.mpr (Nat.zero_lt_of_lt hpq)) hq
  have hm : m * p < q := by
    apply Nat.lt_of_not_le
    intro h
    exact (Nat.not_le.mpr (Nat.sub_lt hceil (Nat.succ_pos 0)))
      ((ceilDiv_le_iff hp).mpr h)
  constructor
  · have hk := ((finite_rank_iff hp hpq).mpr (Nat.le_refl m)).2
    apply Nat.le_antisymm hk
    have hbound : m * (q - p) ≤ rank m p q * q :=
      Nat.le_trans (Nat.mul_le_mul_right (q - p) (Nat.le_succ m))
        (rank_bracket hpq).2
    have hlt := Nat.add_lt_add_of_le_of_lt hbound hm
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hpq),
        ← Nat.succ_mul] at hlt
    apply Nat.le_of_not_lt
    intro h
    exact (Nat.not_le.mpr hlt) (Nat.mul_le_mul_right q h)
  · intro n hn
    apply Nat.le_antisymm (rank_le_succ hpq)
    apply Nat.lt_of_not_le
    intro h
    exact (Nat.not_le.mpr hn) ((finite_rank_iff hp hpq).mp ⟨rank_pos hpq, h⟩)

universe u

/-- The index operation only. For a quantile, scores must be sorted beforehand.
    Missing index gives none; the last observed value is never substituted. -/
def lookupRank {α : Type u} (scores : List α) (p q : Nat) : Option α :=
  scores[rank scores.length p q - 1]?

theorem lookup_none_iff {α : Type u} {scores : List α} {p q : Nat} (hpq : p < q) :
    lookupRank scores p q = none ↔ (scores.length + 1) * p < q := by
  unfold lookupRank
  rw [List.getElem?_eq_none_iff, Nat.le_sub_iff_add_le (rank_pos hpq),
      ← Nat.not_le, ← rank_le_iff hpq, Nat.not_le]
  exact Iff.rfl

theorem lookup_some_iff {α : Type u} {scores : List α} {p q : Nat} (hpq : p < q) :
    (∃ value, lookupRank scores p q = some value) ↔ q ≤ (scores.length + 1) * p := by
  constructor
  · rintro ⟨value, h⟩
    apply Nat.le_of_not_gt
    intro hsmall
    have no := (lookup_none_iff (scores := scores) hpq).mpr hsmall
    rw [no] at h
    cases h
  · intro h
    have hr := (rank_le_iff hpq).mpr h
    have hi := Nat.lt_of_lt_of_le (Nat.sub_lt (rank_pos hpq) (Nat.succ_pos 0)) hr
    exact ⟨_, List.getElem?_eq_getElem hi⟩

/-- Closed interval membership, parametrized by the ordering on endpoints. -/
def inside {α : Type u} [LE α] (lo hi x : α) : Prop := lo ≤ x ∧ x ≤ hi

/-- Any transitive order suffices; no arithmetic or continuity is assumed. -/
theorem inside_of_widen {α : Type u} [LE α]
    (trans : ∀ {a b c : α}, a ≤ b → b ≤ c → a ≤ c)
    {lo hi lo' hi' x : α} (left : lo' ≤ lo) (right : hi ≤ hi')
    (hx : inside lo hi x) : inside lo' hi' x :=
  ⟨trans left hx.1, trans hx.2 right⟩

/-- Concrete symmetric widening on signed integer endpoints. -/
theorem inside_of_larger_radius {c r r' x : Int} (hr : r ≤ r')
    (hx : inside (c - r) (c + r) x) : inside (c - r') (c + r') x :=
  inside_of_widen Int.le_trans (Int.sub_le_sub_left hr c) (Int.add_le_add_left hr c) hx

/- Kernel-reduced boundary checks. No numerical simulation is needed. -/

theorem tenth_boundary :
    minSize 1 10 = 9 ∧ rank 8 1 10 = 9 ∧ rank 9 1 10 = 9 ∧ rank 10 1 10 = 10 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem twentieth_boundary :
    minSize 1 20 = 19 ∧ rank 18 1 20 = 19 ∧ rank 19 1 20 = 19 ∧ rank 20 1 20 = 20 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem nonunit_and_unreduced :
    minSize 2 7 = 3 ∧ rank 2 2 7 = 3 ∧ rank 3 2 7 = 3 ∧
    minSize 10 100 = 9 ∧ rank 9 10 100 = 9 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem zero_and_singleton :
    rank 0 9 10 = 1 ∧ rank 1 9 10 = 1 ∧
    lookupRank ([] : List Nat) 9 10 = none ∧ lookupRank [42] 9 10 = some 42 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem no_clipping :
    lookupRank [1, 2, 3, 4, 5, 6, 7, 8] 1 10 = none ∧
    lookupRank [1, 2, 3, 4, 5, 6, 7, 8, 9] 1 10 = some 9 ∧
    lookupRank [2, 2, 5, 6] 1 2 = some 5 :=
  ⟨rfl, rfl, rfl⟩

theorem endpoint_example :
    inside ((-2 : Int) - 4) (-2 + 4) (-5) :=
  inside_of_larger_radius (c := -2) (r := 3) (r' := 4) (x := -5)
    (by decide) ⟨by decide, by decide⟩

/- Dependency report, one entry for each named theorem. -/
#print axioms ceilDiv_le_iff
#print axioms rank_pos
#print axioms rank_le_succ
#print axioms rank_le_iff
#print axioms rank_eq_succ_iff
#print axioms rank_bracket
#print axioms finite_iff_cross
#print axioms finite_rank_iff
#print axioms sharp_boundary
#print axioms lookup_none_iff
#print axioms lookup_some_iff
#print axioms inside_of_widen
#print axioms inside_of_larger_radius
#print axioms tenth_boundary
#print axioms twentieth_boundary
#print axioms nonunit_and_unreduced
#print axioms zero_and_singleton
#print axioms no_clipping
#print axioms endpoint_example

end ExactSplit
