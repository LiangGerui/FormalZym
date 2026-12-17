/-
Exact quotient and finite-list bounds for rational representatives.
A representative is an integer numerator with a strictly positive integer
denominator; no normalization is needed for the cross-product comparison.
All claims are algebraic, with no correspondence to floating-point evaluation.
-/
import Std

set_option autoImplicit false

namespace RationalBounds

structure Frac where
  num : Int
  den : Int
  den_pos : 0 < den

def whole (a : Int) : Frac := ⟨a, 1, by decide⟩

def le (a b : Frac) : Prop := a.num * b.den ≤ b.num * a.den

def lt (a b : Frac) : Prop := a.num * b.den < b.num * a.den

instance (a b : Frac) : Decidable (le a b) :=
  inferInstanceAs (Decidable (_ ≤ _))

instance (a b : Frac) : Decidable (lt a b) :=
  inferInstanceAs (Decidable (_ < _))

def plus (a b : Frac) : Frac :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def minus (a b : Frac) : Frac :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def times (a b : Frac) : Frac :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def over (a b : Frac) (hb : 0 < b.num) : Frac :=
  ⟨a.num * b.den, a.den * b.num, Int.mul_pos a.den_pos hb⟩

def sum : List Frac → Frac
  | [] => whole 0
  | a :: as => plus a (sum as)

inductive PointwiseLE : List Frac → List Frac → Prop where
  | nil : PointwiseLE [] []
  | cons {a b : Frac} {as bs : List Frac} :
      le a b → PointwiseLE as bs → PointwiseLE (a :: as) (b :: bs)

theorem le_refl (a : Frac) : le a a := Int.le_refl _

theorem lt_iff_sub_pos (a b : Frac) : lt a b ↔ 0 < (minus b a).num := by
  change a.num * b.den < b.num * a.den ↔ 0 < b.num * a.den - a.num * b.den
  exact ⟨Int.sub_pos_of_lt, Int.lt_of_sub_pos⟩

theorem drop_positive_factor {a b c : Int} (hc : 0 < c) : a * c ≤ b * c ↔ a ≤ b := by
  constructor
  · intro h
    by_cases hab : a ≤ b
    · exact hab
    · have hba : b < a := Int.not_le.mp hab
      exact False.elim (Int.not_le_of_gt (Int.mul_lt_mul_of_pos_right hba hc) h)
  · intro h
    exact Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hc)

theorem le_trans {a b c : Frac} (hab : le a b) (hbc : le b c) : le a c := by
  have h₁ := Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt c.den_pos)
  have h₂ := Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt a.den_pos)
  have hh : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by
    calc
      (a.num * c.den) * b.den = (a.num * b.den) * c.den := by
        simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ ≤ (b.num * a.den) * c.den := h₁
      _ = (b.num * c.den) * a.den := by
        simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ ≤ (c.num * b.den) * a.den := h₂
      _ = (c.num * a.den) * b.den := by
        simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  exact (drop_positive_factor b.den_pos).mp hh

theorem plus_mono {a b c d : Frac} (hac : le a c) (hbd : le b d) :
    le (plus a b) (plus c d) := by
  have h₁ := Int.mul_le_mul_of_nonneg_right hac (Int.le_of_lt (Int.mul_pos b.den_pos d.den_pos))
  have h₂ := Int.mul_le_mul_of_nonneg_right hbd (Int.le_of_lt (Int.mul_pos a.den_pos c.den_pos))
  change (a.num * b.den + b.num * a.den) * (c.den * d.den) ≤
    (c.num * d.den + d.num * c.den) * (a.den * b.den)
  rw [Int.add_mul (a.num * b.den) (b.num * a.den) (c.den * d.den),
      Int.add_mul (c.num * d.den) (d.num * c.den) (a.den * b.den)]
  simpa only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using
    Int.add_le_add h₁ h₂

theorem times_mono_nonneg {a b c d : Frac} (hac : le a c) (hbd : le b d)
    (hb : 0 ≤ b.num) (hc : 0 ≤ c.num) : le (times a b) (times c d) := by
  have h₁ := Int.mul_nonneg hb (Int.le_of_lt d.den_pos)
  have h₂ := Int.mul_nonneg hc (Int.le_of_lt a.den_pos)
  change (a.num * b.num) * (c.den * d.den) ≤ (c.num * d.num) * (a.den * b.den)
  simpa only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using Int.mul_le_mul hac hbd h₁ h₂

theorem clear_positive_divisor (a b c : Frac) (hb : 0 < b.num) :
    le (over a b hb) c ↔ le a (times c b) := by
  change (a.num * b.den) * c.den ≤ c.num * (a.den * b.num) ↔
    a.num * (c.den * b.den) ≤ (c.num * b.num) * a.den
  rw [Int.mul_assoc a.num b.den c.den, Int.mul_comm b.den c.den,
    Int.mul_comm a.den b.num, ← Int.mul_assoc c.num b.num a.den]

theorem lower_gap_iff (x y g : Frac) : le (plus x g) y ↔ le g (minus y x) := by
  change (x.num * g.den + g.num * x.den) * y.den ≤ y.num * (x.den * g.den) ↔
    g.num * (y.den * x.den) ≤ (y.num * x.den - x.num * y.den) * g.den
  have hx : (x.num * y.den) * g.den = (x.num * g.den) * y.den := by
    simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hg : g.num * (y.den * x.den) = (g.num * x.den) * y.den := by
    simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hy : (y.num * x.den) * g.den = y.num * (x.den * g.den) :=
    Int.mul_assoc _ _ _
  rw [Int.add_mul, Int.sub_mul, hx, hg, hy]
  exact ⟨Int.le_sub_left_of_add_le, Int.add_le_of_le_sub_left⟩

/-- A lower bound on the positive divisor and an upper bound on the ratio
    of the other factor give a sufficient condition, without assuming the target. -/
theorem ratio_bound (x y k cap g : Frac) (hgap : lt x y) (hx : 0 ≤ x.num)
    (hcap : 0 ≤ cap.num) (hk : le k cap) (hscale : le x g) (hsep : le (plus x g) y) :
    le (over (times k x) (minus y x) ((lt_iff_sub_pos x y).mp hgap)) cap := by
  apply (clear_positive_divisor _ _ _ _).mpr
  exact times_mono_nonneg hk (le_trans hscale ((lower_gap_iff _ _ _).mp hsep)) hx hcap

/-- Any two pointwise ordered finite lists of equal length have ordered sums. -/
theorem sum_mono_of_pointwise {as bs : List Frac} (h : PointwiseLE as bs) :
    le (sum as) (sum bs) := by
  induction h with
  | nil => exact le_refl _
  | cons h₀ _ ih => exact plus_mono h₀ ih

/-- The sum is bounded by one copy of the budget per entry, even for negative entries. -/
theorem sum_uniform_bound (as : List Frac) (b : Frac)
    (h : ∀ a ∈ as, le a b) : le (sum as) (sum (List.replicate as.length b)) := by
  induction as with
  | nil => exact le_refl _
  | cons a as ih =>
    simp only [List.length_cons, List.replicate_succ, sum]
    exact plus_mono (h a (List.mem_cons_self a as)) (ih (fun c hc => h c (List.mem_cons_of_mem a hc)))

theorem hypotheses_inhabited :
    ∃ x y k cap g : Frac, lt x y ∧ 0 ≤ x.num ∧ 0 ≤ cap.num ∧
      le k cap ∧ le x g ∧ le (plus x g) y := by
  refine ⟨⟨1, 2, by decide⟩, ⟨5, 4, by decide⟩, ⟨2, 3, by decide⟩,
    ⟨3, 4, by decide⟩, ⟨3, 4, by decide⟩, ?_⟩
  decide

/-- Merely knowing that the denominator is positive is not sufficient. -/
theorem positive_gap_not_sufficient :
    ∃ x y k cap : Frac, ∃ hgap : lt x y,
      0 < x.num ∧ 0 < k.num ∧ 0 < cap.num ∧
      ¬ le (over (times k x) (minus y x) ((lt_iff_sub_pos x y).mp hgap)) cap := by
  exact ⟨whole 2, whole 3, whole 2, whole 1, by decide, by decide⟩

theorem negative_and_mixed_examples :
    le (sum [⟨-5, 3, by decide⟩, ⟨1, 2, by decide⟩]) (whole 0) ∧
    ¬ le (sum [⟨-1, 5, by decide⟩, ⟨1, 2, by decide⟩]) (whole 0) := by
  decide

end RationalBounds

#print axioms RationalBounds.le_refl
#print axioms RationalBounds.lt_iff_sub_pos
#print axioms RationalBounds.drop_positive_factor
#print axioms RationalBounds.le_trans
#print axioms RationalBounds.plus_mono
#print axioms RationalBounds.times_mono_nonneg
#print axioms RationalBounds.clear_positive_divisor
#print axioms RationalBounds.lower_gap_iff
#print axioms RationalBounds.ratio_bound
#print axioms RationalBounds.sum_mono_of_pointwise
#print axioms RationalBounds.sum_uniform_bound
#print axioms RationalBounds.hypotheses_inhabited
#print axioms RationalBounds.positive_gap_not_sufficient
#print axioms RationalBounds.negative_and_mixed_examples
