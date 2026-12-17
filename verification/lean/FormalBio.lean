/-!
Bounded-domain morphisms. The kernel checks the stated composition and identity theorems.
Tensor, copy, and discard below are definitions, not a complete coherence proof.
The final integer lemma is conditional on a supplied threshold inequality.
-/

namespace FormalBio

/-! ## 1. Bounded-domain morphisms and intermediate inclusion -/

structure BoundedBioMorphism (α β : Type) where
  dom : α → Prop
  cod : β → Prop
  map : α → β
  maps_into : ∀ x, dom x → cod (map x)

namespace BoundedBioMorphism

theorem ext {α β : Type} {f g : BoundedBioMorphism α β}
    (h_dom : f.dom = g.dom)
    (h_cod : f.cod = g.cod)
    (h_map : f.map = g.map) : f = g := by
  cases f
  cases g
  cases h_dom
  cases h_cod
  cases h_map
  rfl

/-- Identity morphism `id_A : (A, D_A) -> (A, D_A)`. -/
def id {α : Type} (domPred : α → Prop) : BoundedBioMorphism α α where
  dom := domPred
  cod := domPred
  map := fun x => x
  maps_into := fun _ hx => hx

/--
  Sequential composition `g ∘ f : (α, f.dom) -> (γ, g.cod)` witnessed by
  intermediate domain inclusion `h_sub : ∀ y, f.cod y → g.dom y`.
  The field `f.maps_into` gives `f(D_X) ⊆ D_Y`, where D_Y is `f.cod`.
  The hypothesis `h_sub` is a separate inclusion `D_Y ⊆ D_{Y'}`, where
  D_{Y'} is `g.dom`. Together these ensure that the image of each
  admissible input to `f` is an admissible input to `g`.
-/
def comp {α β γ : Type}
    (f : BoundedBioMorphism α β)
    (g : BoundedBioMorphism β γ)
    (h_sub : ∀ y, f.cod y → g.dom y) : BoundedBioMorphism α γ where
  dom := f.dom
  cod := g.cod
  map := fun x => g.map (f.map x)
  maps_into := fun x hx => g.maps_into (f.map x) (h_sub (f.map x) (f.maps_into x hx))

/--
  For x in D_X, `f.maps_into` places `f.map x` in `f.cod`.
  The separate assumption `h_sub` then places it in `g.dom`.
  Applying `g.maps_into` places `g.map (f.map x)` in `g.cod`, giving
  `(g ∘ f)(D_X) ⊆ D_Z`.
-/
theorem comp_maps_into {α β γ : Type}
    (f : BoundedBioMorphism α β)
    (g : BoundedBioMorphism β γ)
    (h_sub : ∀ y, f.cod y → g.dom y)
    (x : α) (hx : f.dom x) :
    g.cod ((f.comp g h_sub).map x) :=
  (f.comp g h_sub).maps_into x hx

/-- Categorical associativity of bounded-domain sequential composition. -/
theorem comp_assoc {α β γ δ : Type}
    (f : BoundedBioMorphism α β)
    (g : BoundedBioMorphism β γ)
    (k : BoundedBioMorphism γ δ)
    (h_fg : ∀ y, f.cod y → g.dom y)
    (h_gk : ∀ z, g.cod z → k.dom z) :
    (f.comp g h_fg).comp k h_gk = f.comp (g.comp k h_gk) h_fg := by
  apply ext <;> rfl

/-- Left unit law: `(id f.dom).comp f = f`. -/
theorem id_comp {α β : Type} (f : BoundedBioMorphism α β) :
    (id f.dom).comp f (fun _ hx => hx) = f := by
  apply ext <;> rfl

/-- Right unit law: `f.comp (id f.cod) = f`. -/
theorem comp_id {α β : Type} (f : BoundedBioMorphism α β) :
    f.comp (id f.cod) (fun _ hy => hy) = f := by
  apply ext <;> rfl

/-- Monoidal parallel tensor product `f ⊗ g : (α₁ × α₂) -> (β₁ × β₂)`. -/
def tensor {α₁ β₁ α₂ β₂ : Type}
    (f : BoundedBioMorphism α₁ β₁)
    (g : BoundedBioMorphism α₂ β₂) :
    BoundedBioMorphism (α₁ × α₂) (β₁ × β₂) where
  dom := fun p => f.dom p.1 ∧ g.dom p.2
  cod := fun q => f.cod q.1 ∧ g.cod q.2
  map := fun p => (f.map p.1, g.map p.2)
  maps_into := fun p hp => ⟨f.maps_into p.1 hp.1, g.maps_into p.2 hp.2⟩

/-- Comonoid diagonal duplication `Δ_A : (α, D) -> (α × α, D × D)`. -/
def copy {α : Type} (domPred : α → Prop) :
    BoundedBioMorphism α (α × α) where
  dom := domPred
  cod := fun p => domPred p.1 ∧ domPred p.2
  map := fun x => (x, x)
  maps_into := fun _ hx => ⟨hx, hx⟩

/-- Comonoid counit / terminal discard `!_A : (α, D) -> (Unit, True)`. -/
def discard {α : Type} (domPred : α → Prop) :
    BoundedBioMorphism α Unit where
  dom := domPred
  cod := fun _ => True
  map := fun _ => ()
  maps_into := fun _ _ => True.intro

end BoundedBioMorphism

/-! ## Conditional integer inequalities -/

/-- Positive denominators, positive margin, and an assumed cleared threshold. -/
def ConformalCascadeJunctionSafe
    (p1 q1 p2 q2 pK qK pI qI : Int) : Prop :=
  p1 > 0 ∧ q1 > 0 ∧ p2 > 0 ∧ q2 > 0 ∧ pK ≥ 0 ∧ qK > 0 ∧ pI ≥ 0 ∧ qI > 0 ∧
  p1 * q2 < p2 * q1 ∧
  pK * p1 * q2 * qI ≤ pI * qK * (p2 * q1 - p1 * q2)

/-- Derives a positive integer margin and negative sum, and carries forward the assumed inequality. -/
theorem conformal_cascade_steady_state_safe
    (p1 q1 p2 q2 pK qK pI qI : Int)
    (h_safe : ConformalCascadeJunctionSafe p1 q1 p2 q2 pK qK pI qI)
    (dg1_num dg2_num : Int)
    (h_dg1 : dg1_num < 0)
    (h_dg2 : dg2_num < 0) :
    (p2 * q1 - p1 * q2 > 0) ∧
    (pK * p1 * q2 * qI ≤ pI * qK * (p2 * q1 - p1 * q2)) ∧
    (dg1_num + dg2_num < 0) := by
  rcases h_safe with ⟨_, _, _, _, _, _, _, _, h_cap, h_int⟩
  refine ⟨?_, h_int, ?_⟩
  · omega
  · omega

end FormalBio

#print axioms FormalBio.BoundedBioMorphism.ext
#print axioms FormalBio.BoundedBioMorphism.comp_maps_into
#print axioms FormalBio.BoundedBioMorphism.comp_assoc
#print axioms FormalBio.BoundedBioMorphism.id_comp
#print axioms FormalBio.BoundedBioMorphism.comp_id
#print axioms FormalBio.conformal_cascade_steady_state_safe
