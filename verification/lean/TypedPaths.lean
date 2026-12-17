/-
  TypedPaths.lean   |   Standalone, Lean 4.12.0 (Init only)
  A list describes directed edges in traversal order. No inhabitedness,
  finiteness, or order is imposed on the type of objects or edges.
  Decidable equality of objects is needed for executable 'run', not
  for declarative 'Walk', path composition, or the faithful action.
  Axiom checks of all public theorems appear at the end. Run:
    lean TypedPaths.lean
-/
import Init
set_option autoImplicit false

universe u v w

namespace TypedPaths

variable {S : Type u} {E : Type v}
variable (src dst : E → S)

/-- The empty list does not demand a particular start. -/
def Starts (s : S) : List E → Prop
  | [] => True
  | e :: _ => s = src e

/-- Purely local, adjacent-edge compatibility. -/
def WF : List E → Prop
  | [] => True
  | e :: es => WF es ∧ Starts src (dst e) es

/-- The last target, defaulting to s for the empty list. Not a validity test. -/
def finish (s : S) : List E → S
  | [] => s
  | e :: es => finish (dst e) es

/-- Declarative, endpoint-indexed validity; works even without DecidableEq. -/
def Walk (x : S) (es : List E) (y : S) : Prop :=
  WF src dst es ∧ Starts src x es ∧ finish dst x es = y

section Paths
variable {x y z t : S}

theorem walk_nil : Walk src dst x [] y ↔ x = y :=
  ⟨fun h => h.2.2, fun h => ⟨True.intro, True.intro, h⟩⟩

theorem walk_append {p q : List E} (hp : Walk src dst x p y)
    (hq : Walk src dst y q z) : Walk src dst x (p ++ q) z := by
  induction p generalizing x with
  | nil =>
    have xy : x = y := hp.2.2
    exact xy.symm ▸ hq
  | cons e es ih =>
    have he : Walk src dst (dst e) es y := ⟨hp.1.1, hp.1.2, hp.2.2⟩
    have h := ih (x := dst e) he
    exact ⟨⟨h.1, h.2.1⟩, hp.2.1, h.2.2⟩

/-- Relational composition is also exact when equality on S is not decidable. -/
theorem walk_append_iff (p q : List E) :
    Walk src dst x (p ++ q) z ↔
      ∃ m, Walk src dst x p m ∧ Walk src dst m q z := by
  constructor
  · induction p generalizing x with
    | nil =>
      intro h
      exact ⟨x, ⟨True.intro, True.intro, rfl⟩, h⟩
    | cons e es ih =>
      intro h
      have he : Walk src dst (dst e) (es ++ q) z := ⟨h.1.1, h.1.2, h.2.2⟩
      obtain ⟨m, hp, hq⟩ := ih (x := dst e) he
      exact ⟨m, ⟨⟨hp.1, hp.2.1⟩, h.2.1, hp.2.2⟩, hq⟩
  · rintro ⟨_, hp, hq⟩
    exact walk_append src dst hp hq

/-- Reprove the two list laws by structural recursion to keep the
    complete axiom report empty even with this version of Init. -/
private theorem app_nil : ∀ l : List E, l ++ [] = l
  | [] => rfl
  | e :: es => congrArg (List.cons e) (app_nil es)

private theorem app_assoc (p q r : List E) : (p ++ q) ++ r = p ++ (q ++ r) := by
  induction p with
  | nil => rfl
  | cons e es ih => exact congrArg (List.cons e) ih

abbrev Path (a b : S) := { es : List E // Walk src dst a es b }

def idPath (a : S) : Path src dst a a := ⟨[], True.intro, True.intro, rfl⟩

def comp (p : Path src dst x y) (q : Path src dst y z) : Path src dst x z :=
  ⟨p.val ++ q.val, walk_append src dst p.property q.property⟩

theorem comp_left_id (p : Path src dst x y) :
    comp src dst (idPath src dst x) p = p := rfl

theorem comp_right_id (p : Path src dst x y) :
    comp src dst p (idPath src dst y) = p :=
  Subtype.ext (app_nil p.val)

theorem comp_assoc (p : Path src dst x y) (q : Path src dst y z)
    (r : Path src dst z t) :
    comp src dst (comp src dst p q) r = comp src dst p (comp src dst q r) :=
  Subtype.ext (app_assoc p.val q.val r.val)

/-- The disjoint union of paths with a fixed target. -/
abbrev Prefix (a : S) := Σ b : S, Path src dst b a

/-- Retain the history, not just the endpoint. -/
def act (p : Path src dst x y) (h : Prefix src dst x) : Prefix src dst y :=
  ⟨h.1, comp src dst h.2 p⟩

theorem act_id (h : Prefix src dst x) :
    act src dst (idPath src dst x) h = h := by
  cases h with
  | mk a p =>
    exact congrArg (fun b : Path src dst a x => (⟨a, b⟩ : Prefix src dst x))
      (comp_right_id src dst p)

theorem act_comp (p : Path src dst x y) (q : Path src dst y z)
    (h : Prefix src dst x) :
    act src dst (comp src dst p q) h = act src dst q (act src dst p h) := by
  cases h with
  | mk a r =>
    exact congrArg (fun b : Path src dst a z => (⟨a, b⟩ : Prefix src dst z))
      (comp_assoc src dst r p q).symm

/-- Hom-wise injectivity: equality of actions at every input implies
    equality of the two parallel paths. Evaluating on the identity suffices. -/
theorem act_faithful (p q : Path src dst x y)
    (h : ∀ r, act src dst p r = act src dst q r) : p = q := by
  have he := h ⟨x, idPath src dst x⟩
  exact Subtype.ext (congrArg (fun r : Prefix src dst y => r.2.val) he)

theorem act_injective (p q : Path src dst x y)
    (h : act src dst p = act src dst q) : p = q :=
  act_faithful src dst p q (congrFun h)

end Paths

section Execution
variable [DecidableEq S]

def run (s : S) : List E → Option S
  | [] => some s
  | e :: es => if s = src e then run (dst e) es else none

theorem run_nil (s t : S) : run src dst s [] = some t ↔ s = t := by
  exact ⟨Option.some.inj, congrArg some⟩

theorem run_iff (s t : S) (es : List E) :
    run src dst s es = some t ↔
      WF src dst es ∧ Starts src s es ∧ finish dst s es = t := by
  induction es generalizing s with
  | nil =>
    exact ⟨fun h => ⟨True.intro, True.intro, Option.some.inj h⟩,
           fun h => congrArg some h.2.2⟩
  | cons e es ih =>
    change (if s = src e then run src dst (dst e) es else none) = some t ↔
      (WF src dst es ∧ Starts src (dst e) es) ∧ s = src e ∧ finish dst (dst e) es = t
    cases Decidable.em (s = src e) with
    | inl hs =>
      rw [if_pos hs]
      constructor
      · intro h
        obtain ⟨hw, hb, ht⟩ := (ih (dst e)).mp h
        exact ⟨⟨hw, hb⟩, hs, ht⟩
      · rintro ⟨⟨hw, hb⟩, _, ht⟩
        exact (ih (dst e)).mpr ⟨hw, hb, ht⟩
    | inr hs =>
      rw [if_neg hs]
      exact ⟨fun h => (nomatch h), fun h => (hs h.2.1).elim⟩

theorem run_iff_walk (s t : S) (es : List E) :
    run src dst s es = some t ↔ Walk src dst s es t :=
  run_iff src dst s t es

theorem succeeds_iff (s : S) (es : List E) :
    (∃ t, run src dst s es = some t) ↔
      WF src dst es ∧ Starts src s es := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := h
    obtain ⟨hw, hs, _⟩ := (run_iff src dst s t es).mp ht
    exact ⟨hw, hs⟩
  · rintro ⟨hw, hs⟩
    exact ⟨_, (run_iff src dst s _ es).mpr ⟨hw, hs, rfl⟩⟩

/-- Quantifying away the start needs an object even for []. -/
theorem exists_run_iff (es : List E) :
    (∃ s t, run src dst s es = some t) ↔ WF src dst es ∧ Nonempty S := by
  constructor
  · rintro ⟨s, t, h⟩
    exact ⟨((run_iff src dst s t es).mp h).1, ⟨s⟩⟩
  · rintro ⟨hw, ⟨s⟩⟩
    cases es with
    | nil => exact ⟨s, s, rfl⟩
    | cons e es =>
      exact ⟨src e, (succeeds_iff src dst (src e) (e :: es)).mpr ⟨hw, rfl⟩⟩

theorem run_append (s : S) (p q : List E) :
    run src dst s (p ++ q) =
      (run src dst s p).bind (fun t => run src dst t q) := by
  induction p generalizing s with
  | nil => rfl
  | cons e es ih =>
    change (if s = src e then run src dst (dst e) (es ++ q) else none) =
      (if s = src e then run src dst (dst e) es else none).bind
        (fun t => run src dst t q)
    cases Decidable.em (s = src e) with
    | inl hs => rw [if_pos hs, if_pos hs]; exact ih (dst e)
    | inr hs => rw [if_neg hs, if_neg hs]; rfl

theorem run_append_iff (s t : S) (p q : List E) :
    run src dst s (p ++ q) = some t ↔
      ∃ m, run src dst s p = some m ∧ run src dst m q = some t := by
  rw [run_append]
  constructor
  · intro h
    cases hm : run src dst s p with
    | none => rw [hm] at h; exact nomatch h
    | some m => rw [hm] at h; exact ⟨m, rfl, h⟩
  · rintro ⟨m, hm, ht⟩
    rw [hm]
    exact ht

end Execution

/-- An additive monoid; commutativity is not needed. -/
structure WeightOps (M : Type w) where
  zero : M
  plus : M → M → M
  zero_plus : ∀ a, plus zero a = a
  plus_zero : ∀ a, plus a zero = a
  assoc : ∀ a b c, plus (plus a b) c = plus a (plus b c)

section Weights
variable {M : Type w} (ops : WeightOps M) (cost : E → M)

def weight : List E → M
  | [] => ops.zero
  | e :: es => ops.plus (cost e) (weight es)

theorem weight_nil : weight ops cost [] = ops.zero := rfl

theorem weight_singleton (e : E) : weight ops cost [e] = cost e :=
  ops.plus_zero (cost e)

theorem weight_append (p q : List E) :
    weight ops cost (p ++ q) = ops.plus (weight ops cost p) (weight ops cost q) := by
  induction p with
  | nil => exact (ops.zero_plus (weight ops cost q)).symm
  | cons e es ih =>
    change ops.plus (cost e) (weight ops cost (es ++ q)) =
      ops.plus (ops.plus (cost e) (weight ops cost es)) (weight ops cost q)
    rw [ih, ops.assoc]

theorem weight_comp {x y z : S} (p : Path src dst x y) (q : Path src dst y z) :
    weight ops cost (comp src dst p q).val =
      ops.plus (weight ops cost p.val) (weight ops cost q.val) :=
  weight_append ops cost p.val q.val

end Weights

namespace Counterexample

/-- Two loops at one object, with distinct costs. -/
def atPoint (_ : Bool) : Unit := ()
def value (e : Bool) : Nat := if e then 2 else 1
def natOps : WeightOps Nat := ⟨0, Nat.add, Nat.zero_add, Nat.add_zero, Nat.add_assoc⟩

theorem value_injective (a b : Bool) (h : value a = value b) : a = b := by
  cases a <;> cases b
  · rfl
  · exact Nat.noConfusion (Nat.succ.inj (show Nat.succ 0 = Nat.succ 1 from h))
  · exact Nat.noConfusion (Nat.succ.inj (show Nat.succ 1 = Nat.succ 0 from h))
  · rfl

/-- Even jointly observing the endpoint and an additive cost fails to
    distinguish these two different executable lists. -/
theorem collision :
    ([false, false] : List Bool) ≠ [true] ∧
    run atPoint atPoint () [false, false] = some () ∧
    run atPoint atPoint () [true] = some () ∧
    weight natOps value [false, false] = weight natOps value [true] :=
  ⟨fun h => (nomatch h), rfl, rfl, rfl⟩

end Counterexample

end TypedPaths

#print axioms TypedPaths.walk_nil
#print axioms TypedPaths.walk_append
#print axioms TypedPaths.walk_append_iff
#print axioms TypedPaths.comp_left_id
#print axioms TypedPaths.comp_right_id
#print axioms TypedPaths.comp_assoc
#print axioms TypedPaths.act_id
#print axioms TypedPaths.act_comp
#print axioms TypedPaths.act_faithful
#print axioms TypedPaths.act_injective
#print axioms TypedPaths.run_nil
#print axioms TypedPaths.run_iff
#print axioms TypedPaths.run_iff_walk
#print axioms TypedPaths.succeeds_iff
#print axioms TypedPaths.exists_run_iff
#print axioms TypedPaths.run_append
#print axioms TypedPaths.run_append_iff
#print axioms TypedPaths.weight_nil
#print axioms TypedPaths.weight_singleton
#print axioms TypedPaths.weight_append
#print axioms TypedPaths.weight_comp
#print axioms TypedPaths.Counterexample.value_injective
#print axioms TypedPaths.Counterexample.collision
