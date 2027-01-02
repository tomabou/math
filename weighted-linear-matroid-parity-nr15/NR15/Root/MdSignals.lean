import NR15.Root.MdSchedule
import NR15.Root.MdPrint
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew
open Wedge.Recover Ledger
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {m : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V m} {D : V → Act F m} {θ ρ : (Fin m) → (Fin m)} {π₀ π χ τ π₁ χ₂ p₂ s₂ : (Fin m) → ℤ}
  {l : ℤ} {j₀ i₀ : (Fin m)} {H : Form F ((Fin m) → F)}
  {Γ : V → Upper (Fin m)} {U : V → (Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F))} {P : V → Tagged F (Fin m) (Fin m)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {Q Q' : FamilyOut F (Fin m)}
  {A₀ A₁ G₀ G₁ : Ext F ((Fin m) → F) ≃ₗ[F] Ext F ((Fin m) → F)}

variable {z : Storage B D θ π₀ Γ U P}

open Replace.Adaptive
open scoped Classical
variable {r₃ : Session F (Fin m)} {r₄ : ℕ → ℤ} {Δ : Set (Fin m)} {idx : ℕ}
variable {κ : Archive F (Fin m)} {top : ℕ → ℕ} {bottom : V → ℕ} {time : V → ℤ}
  {o₀ : ℕ} {v₁ : Fin m → F}
  {w₁ w₂ : ℤ}

local notation "Op" => Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)

open Crop Circuit
variable {Y₀ : Type} [Fintype Y₀] [DecidableEq Y₀]
  {ε₀ : Fin m ↪ Y₀} {slots₀ : Slots V ε₀}
variable {Λ : Set (Fin m)} {j₃ : Y₀} {K : Form F (Y₀ → F)}
  {g₀ : Fin m → F} {f₀ : Dual F (Y₀ → F)}
  {Z₀ : List (Fin m)} {φ : Fin m → Fin m}
local notation "e₀" => (Function.Embedding.refl (Fin m))

theorem self_tracks (A₀ : Op) : Tracks e₀ A₀ A₀ := by
  have v : ∀ z : Ext F (Fin m → F), push (incl F e₀) z = z := by
    intro z
    induction z using Wedge.induction with
    | scalar => simp
    | add _ _ h k => rw [map_add,h,k]
    | left x a k =>
      rw [map_mul,k,push_gen,show incl F e₀ a = a from take_incl e₀ a]
  intro z
  rw [v,v]

theorem Storage.compiled (z : Storage B D θ π₀ Γ U P) (op : ∀ g, Spin (U g))
    (slots : Slots V ε₀) (a : l₀.Nodup) (v : ∀ g, B.legal g (D g)) (A : Form F (Fin m → F)) :
    Route ((e₀).trans ε₀) A (Ledger.chain B U D l₀)
      (contactForm slots B U D l₀ (Pad e₀ A)) (slots.positions l₀)
      ((Crop.take F e₀).comp ((Crop.take F ε₀).comp (stages slots B U D l₀).transfer)) := by
  have h := schedule slots a B (fun g => (z.fixedFunction g).one) op D (Pad e₀ A)
  dsimp only at h
  rw [(Ledger.isolate slots z.fixedFunction v).stages a] at h
  exact h.crop (self_tracks _)

theorem Storage.chain_spin (z : Storage B D θ π₀ Γ U P) (op : ∀ g, Spin (U g))
    (l₀ : List V) : Spin (Ledger.chain B U D l₀) := by
  induction l₀ with
  | nil => exact fun t => ⟨t,fun _ => rfl⟩
  | cons g k ih => exact ((op g).chain (z.path g).proper.held.spin).chain ih
theorem inscribed (q : ClosedCuts e₀ B Λ S₀)
    (z : Storage B D θ π₀ Γ U P)
    (m : g ∈ S₀) : slots₀.cell B.area g ⊆ Ledger.augmented e₀ slots₀ Λ S₀ := by
  rintro z₀ (⟨i,h,rfl⟩|rfl|rfl)
  · obtain ⟨u,rfl⟩ := show ∃ k, e₀ k = i from ⟨i,rfl⟩
    exact .inl ⟨u,q.inside g m u h,rfl⟩
  · exact .inr ⟨g,m,.inr rfl⟩
  · exact .inr ⟨g,m,.inl rfl⟩

theorem silent (q : ClosedCuts e₀ B Λ S₀)
    (z : Storage B D θ π₀ Γ U P)
    (i : Isolated slots₀ B U D) (a : l₀.Nodup) (b : l₀.toFinset = S₀) :
    Quiet (Ledger.augmented e₀ slots₀ Λ S₀) (stages slots₀ B U D l₀) := by
  rw [← i.stages a]
  apply Quiet.series
  intro g h
  exact (i.component g).more (inscribed q z (by rw [← b];exact List.mem_toFinset.mpr h))

theorem roll (q : ClosedCuts e₀ B Λ S₀)
    (z : Storage B D θ π₀ Γ U P)
    (i : Isolated slots₀ B U D) (a : l₀.Nodup) (b : l₀.toFinset = S₀)
    (h : j₃ ∈ Ledger.augmented e₀ slots₀ Λ S₀) :
    Deferred.supported Λ (rollBack e₀ slots₀ B U D l₀ (axis F j₃)) := by
  intro j u
  have m : ε₀ (e₀ j) ∉ Ledger.augmented e₀ slots₀ Λ S₀ := mt (Ledger.ordinary _).mp u
  change (stages slots₀ B U D l₀).transfer (axis F j₃) (ε₀ (e₀ j)) = 0
  rw [(silent q z i a b).row _ m]
  exact supported.basis h _ m

theorem compare {A : Form F (Fin m → F)}
    (q : ClosedCuts e₀ B Λ S₀)
    (z : Storage B D θ π₀ Γ U P)
    (i : Isolated slots₀ B U D) (a : l₀.Nodup) (b : l₀.toFinset = S₀)
    (t : CutList l₁)
    (w : ∀ i ∈ Λ, ∀ j ∈ Λ, A.val (axis F i) (axis F j) = H.val (axis F i) (axis F j))
    {j k : Y₀}
    (f : j ∈ Ledger.augmented e₀ slots₀ Λ S₀) (g : k ∈ Ledger.augmented e₀ slots₀ Λ S₀) :
    (contactForm slots₀ B U D l₀ (Pad e₀ A)).val (axis F j) (axis F k) =
      (contactForm slots₀ B U D l₁ (Pad e₀ H)).val (axis F j) (axis F k) := by
  let M := stages slots₀ B U D
  let R := rollBack e₀ slots₀ B U D
  change (M l₀).contact.val (axis F j) (axis F k) +
    A.val (R l₀ (axis F j)) (R l₀ (axis F k)) =
    (M l₁).contact.val (axis F j) (axis F k) +
    H.val (R l₁ (axis F j)) (R l₁ (axis F k))
  obtain ⟨u,v⟩ := q.read i a b t f
  have y := (q.read i a b t g).1
  rw [same_eval (roll q z i a b f) (roll q z i a b g) w]
  simp only [M,R,rollBack,LinearMap.comp_apply,u,v,y]

theorem sample
    (q : ClosedCuts e₀ B Λ S₀)
    (z : Storage B D θ π₀ Γ U P)
    (op : ∀ g, Spin (U g)) (ok : ∀ g, B.legal g (D g)) (a : l₀.Nodup) (b : l₀.toFinset = S₀)
    (t : CutList l₁) (slots : Slots V ε₀)
    (sp : Spin A₀) (one : A₀ 1 = 1)
    (w : ∀ i ∈ Λ, ∀ j ∈ Λ, (form A₀).val (axis F i) (axis F j) = H.val (axis F i) (axis F j))
    (u : Z₀.Nodup) (v : ∀ i ∈ Z₀, i ∈ Λ) (j : Fin m) :
    let W := Z₀.map ((e₀).trans ε₀) ++ (slots.positions l₀).reverse
    W.Nodup ∧ Trial ((e₀).trans ε₀) Λ ((Ledger.chain B U D l₀).trans A₀) j Z₀
      (contactForm slots B U D l₁ (Pad e₀ H)) W
      ((tipForm A₀ j).comp (rollBack e₀ slots B U D l₁)) := by
  let M := middle sp (vac_ne one)
  have r := z.compiled op slots a ok (form A₀)
  have g := r.pushed Z₀ j M Λ
  rw [show assembled (form A₀) M = A₀ from assembled_eq sp one] at g
  have cover (i) (f : i ∈ Z₀.map ((e₀).trans ε₀) ++ (slots.positions l₀).reverse) :
      i ∈ Ledger.augmented e₀ slots Λ S₀ := by
    rcases List.mem_append.mp f with m|m
    · obtain ⟨i,m',rfl⟩ := List.mem_map.mp m
      exact .inl ⟨i,v _ m',rfl⟩
    obtain ⟨k,h,d⟩ := slots.contains.mp (List.mem_reverse.mp m)
    exact .inr ⟨k,b ▸ List.mem_toFinset.mpr h,d⟩
  have h := Ledger.isolate slots z.fixedFunction ok
  refine ⟨r.nodup u,?_⟩
  intro i f
  rw [g i f]
  apply signal_local (r:=Ledger.augmented e₀ slots Λ S₀) (.inl ⟨i,f,rfl⟩) cover
    (fun _ k _ y => compare q z h a b t w k y)
  intro i s
  change tipForm A₀ j (rollBack e₀ slots B U D l₀ (axis F i)) = _
  simp only [rollBack,LinearMap.comp_apply,(q.read h a b t s).1]

theorem use_answer {w d : ℤ}
    (h : Question e₀ slots₀ B U D l₁ H r₃ r₄ Δ idx Λ w d l (tipForm A₀ j₀))
    (z : Storage B D θ π₀ Γ U P)
    (op : ∀ g, Spin (U g)) (ok : ∀ g, B.legal g (D g)) (a : l₀.Nodup)
    (c : ClosedCuts e₀ B Λ l₀.toFinset) (t : CutList l₁)
    (sp : Spin A₀) (one : A₀ 1 = 1)
    (b : ∀ i ∈ Λ, ∀ j ∈ Λ, physical (form A₀) i j = physical H i j) :
    Redo r₃ r₄ Δ idx Λ w d l j₀ ((Ledger.chain B U D l₀).trans A₀) := by
  refine ⟨h.valid,h.zone,h.time,h.price,h.grade,?_⟩
  intro X Y k n u sid v vacant remote
  have ans := h.request _ _ a c n u
  obtain ⟨m,r⟩ := sample c z op ok a rfl t slots₀ sp one b n (fun _ i => ((u _).mp i).1) j₀
  exact ans.apply ((z.chain_spin op _).chain sp) r m sid v vacant remote

theorem sources (z : Storage B D θ π₀ Γ U P)
    (op : ∀ g, Spin (U g)) (ok : ∀ g, B.legal g (D g)) (t : CutList l₁)
    (given : ∀ o, o < κ.count → ∀ j, (κ.flags o).1 = (κ.axes j).val →
      ∀ f : Dual F (Fin m → F), (∀ i, κ.past o i = f (axis F i)) →
        Question e₀ slots₀ B U D l₁ H r₃ r₄ Δ (top o) {i | κ.zone o i}
          (κ.flags o).2.2.1 (χ₂ j) (κ.flags o).2.2.2.1 f) :
    Sources z κ π₁ χ₂ H top r₃ r₄ Δ := by
  intro o Λ π p s l j v A₀ b sp co h l₀ n c
  have g := given _ b.old.valid _ b.old.pin _ b.tip
  rw [show {i | κ.zone o i} = Λ from Set.ext b.old.area,b.old.time,
    b.old.base,← (b.same j h).2] at g
  exact use_answer g z op ok n c t sp co.one b.contact


end NR53.Wedge.Spin.Deferred.Nested
namespace NR53.Wedge.Spin.Deferred.Circuit
open Matrix Finset Module Skew Crop
open scoped Classical
variable {F I J : Type} [Field F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "E" => Ext F (J → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {e : I ↪ J} {z z' y : J} {W : List J}
  {L S : Set I} {a b i j : I} {X : List I}
  {A H Z : Form F (I → F)} {K : Form F (J → F)}
  {P : (J → F) →ₗ[F] (I → F)} {B C G : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {M : (I → F) ≃ₗ[F] (I → F)} {f : (I → F) →ₗ[F] (I → F)}
  {p s : I → ℤ}

theorem principal_nested (r : Route e (forestForm A C) B K W P) {α : Upper I} {ρ φ : I → I}
    {π σ q : I → ℤ} {γ ξ : ℤ} (h : Spin C) (h₁ : C 1 = 1)
    (c : Deferred.Nested.Restored α ρ φ L π σ p γ ξ A (B.trans C) X q Z) :
    (X.map e ++ W.reverse).Nodup ∧ Regular (corner (physical K) (X.map e ++ W.reverse)) ∧
      ∀ R : Matrix J J F, Principal (X.map e ++ W.reverse) (physical K) R →
        R.submatrix e e = physical Z := by
  have n := r.nodup c.nodup
  have o := r.one X
  rw [← forestForm_vac A h h₁] at o
  have nz := o.trans_ne c.nonzero
  refine ⟨n,(criterion n).mp nz,?_⟩
  intro R v
  have eq := v.unique ((Spin.equation n nz).principal (K.table_alt _))
  rw [eq]
  ext i j
  change (form (rootFlip K (X.map e ++ W.reverse))).val (axis F (e i)) (axis F (e j)) =
    Z.val (axis F i) (axis F j)
  have d := r.two X i j
  rw [← forestForm_vac A h h₁] at d
  have e₀ := c.equation (basisElt F i * basisElt F j)
  rw [form_apply,o,d]
  change vac (A.C ((B.trans C) _)) / vac (A.C ((B.trans C) _)) = _
  rw [e₀,mul_div_cancel_right₀ _ c.nonzero]
  rw [basisElt,basisElt,Z.expand]
  simp [CliffordAlgebra.contractLeft_ι]


end NR53.Wedge.Spin.Deferred.Circuit
