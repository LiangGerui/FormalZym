/-
A general finite-dimensional relaxation: an integer-coordinate Euclidean ball
is contained in its coordinate box. Coordinates and radius may be interpreted
as numerators in any one common positive unit 1/d. In that representation
clearing the positive d (or d²) leaves the same integer inequalities.
This file does not relate machine numbers or solver return codes to the sets.
-/
import Std

set_option autoImplicit false

namespace GeometricRelaxation

def normSq : List Int → Int
  | [] => 0
  | x :: xs => x * x + normSq xs

def Ball (radius : Int) (p : List Int) : Prop :=
  0 ≤ radius ∧ normSq p ≤ radius * radius

def Box (radius : Int) : List Int → Prop
  | [] => 0 ≤ radius
  | x :: xs => -radius ≤ x ∧ x ≤ radius ∧ Box radius xs

instance (radius : Int) (p : List Int) : Decidable (Ball radius p) :=
  inferInstanceAs (Decidable (_ ∧ _))

def decideBox (radius : Int) : (p : List Int) → Decidable (Box radius p)
  | [] => inferInstanceAs (Decidable (0 ≤ radius))
  | x :: xs =>
    letI := decideBox radius xs
    inferInstanceAs (Decidable (-radius ≤ x ∧ x ≤ radius ∧ Box radius xs))

instance (radius : Int) (p : List Int) : Decidable (Box radius p) :=
  decideBox radius p

theorem square_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := Int.le_of_lt (Int.neg_pos_of_neg (Int.not_le.mp h))
    simpa only [Int.neg_mul_neg] using Int.mul_nonneg hn hn

theorem normSq_nonneg (xs : List Int) : 0 ≤ normSq xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    exact Int.add_nonneg (square_nonneg x) ih

theorem coordinate_le_of_square_le {r x : Int} (hr : 0 ≤ r)
    (h : x * x ≤ r * r) : -r ≤ x ∧ x ≤ r := by
  constructor
  · by_cases hx : -r ≤ x
    · exact hx
    · have hneg : r < -x := by
        have hh := Int.neg_lt_neg (Int.not_le.mp hx)
        simpa only [Int.neg_neg] using hh
      have hs := Int.mul_self_lt_mul_self hr hneg
      rw [Int.neg_mul_neg] at hs
      exact False.elim (Int.not_le_of_gt hs h)
  · by_cases hx : x ≤ r
    · exact hx
    · exact False.elim (Int.not_le_of_gt (Int.mul_self_lt_mul_self hr (Int.not_le.mp hx)) h)

/-- One implication for every finite dimension, including dimension zero. -/
theorem ball_subset_box {r : Int} {p : List Int} (h : Ball r p) : Box r p := by
  rcases h with ⟨hr, hsq⟩
  induction p with
  | nil => exact hr
  | cons x xs ih =>
    change x * x + normSq xs ≤ r * r at hsq
    have h₁ : x * x ≤ r * r :=
      Int.le_trans (by simpa only [Int.add_zero] using
        Int.add_le_add_left (normSq_nonneg xs) (x * x)) hsq
    have h₂ : normSq xs ≤ r * r :=
      Int.le_trans (by simpa only [Int.zero_add] using
        Int.add_le_add_right (square_nonneg x) (normSq xs)) hsq
    exact ⟨(coordinate_le_of_square_le hr h₁).1, (coordinate_le_of_square_le hr h₁).2, ih h₂⟩

/-- Any property valid on the whole relaxation holds on the original. -/
theorem prove_on_ball_from_box {r : Int} {P : List Int → Prop}
    (h : ∀ p, Box r p → P p) : ∀ p, Ball r p → P p :=
  fun p hp => h p (ball_subset_box hp)

/-- Infeasibility of the relaxed constraints implies original infeasibility. -/
theorem no_ball_witness_of_no_box_witness {r : Int} {P : List Int → Prop}
    (h : ¬ ∃ p, Box r p ∧ P p) : ¬ ∃ p, Ball r p ∧ P p :=
  fun ⟨p, hp, hP⟩ => h ⟨p, ball_subset_box hp, hP⟩

theorem the_relaxation_is_inhabited (r : Int) (hr : 0 ≤ r) (n : Nat) :
    Ball r (List.replicate n 0) := by
  have h : normSq (List.replicate n 0) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ, normSq, ih, Int.zero_mul, Int.zero_add]
  refine ⟨hr, ?_⟩
  rw [h]
  exact square_nonneg r

theorem closed_boundary_is_included :
    Ball 5 [3, 4, 0] ∧ Box 5 [3, 4, 0] ∧ normSq [3, 4, 0] = 5 * 5 := by
  decide

/-- Even a strictly interior box point may fail the original ball. -/
theorem strict_box_counterexample :
    Box 5 [4, 4] ∧ (-5 : Int) < 4 ∧ (4 : Int) < 5 ∧ ¬ Ball 5 [4, 4] := by
  decide

/-- A witness of a relaxed system need not witness the original system. -/
theorem witness_converse_fails :
    (∃ p, Box 5 p ∧ p = [4, 4]) ∧ ¬ (∃ p, Ball 5 p ∧ p = [4, 4]) := by
  refine ⟨⟨[4, 4], strict_box_counterexample.1, rfl⟩, ?_⟩
  rintro ⟨p, hp, rfl⟩
  exact strict_box_counterexample.2.2.2 hp

end GeometricRelaxation

#print axioms GeometricRelaxation.square_nonneg
#print axioms GeometricRelaxation.normSq_nonneg
#print axioms GeometricRelaxation.coordinate_le_of_square_le
#print axioms GeometricRelaxation.ball_subset_box
#print axioms GeometricRelaxation.prove_on_ball_from_box
#print axioms GeometricRelaxation.no_ball_witness_of_no_box_witness
#print axioms GeometricRelaxation.the_relaxation_is_inhabited
#print axioms GeometricRelaxation.closed_boundary_is_included
#print axioms GeometricRelaxation.strict_box_counterexample
#print axioms GeometricRelaxation.witness_converse_fails
