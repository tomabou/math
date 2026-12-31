import NR53.WideLabTrialProject
import NR53.WideLabRedoResult
import NR53.GroveAnswers

/-! The global auxiliary board and the local branch board agree on every tested entry. No assumptions on the entries between other branches are used. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
open scoped Classical
namespace Ledger
variable {F : Type} [Field F] [DecidableEq F]
  {n m : ℕ} {L S : Set (Fin n)} {p s : Fin n → ℤ} {a b i j : Fin n}
  {M : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {A Z : Form F (Fin n → F)} {G : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r t ℓ : ℕ} {l : ℤ} {u : Ids}
  {Y X : Type} {J : Type*} {T : J → ℝ}
open Branched
variable {α : Addresses} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m} {σ : Fin m → Bool}
variable {o : Order F} {v : Log F} {w : J → Order F}
variable {V : Type} [Fintype V] {g : V} {b₀ : ℕ}
variable {B : Base V n} {D : V → Act F n} {k : ℕ}
open Crop
variable {c : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {ρ φ ψ : Fin m → Fin m} {π χ τ χ₁ : Fin m → ℤ} {H : Form F (Fin m → F)}
  {c' : Upper (Fin t)} {ρ' : Fin t → Fin t} {π' χ' : Fin t → ℤ}
variable {D' : V → Act F n} {Z₀ W : List (Fin m)}
variable {i₀ j₀ a₀ b₀ : Fin m} {d₁ : Act F n} {d₂ : Act F m}
open Wedge.Recover
variable [DecidableEq V]
variable {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Tagged F (Fin n) (Fin p₁)}
  {π₀ : Fin n → ℤ} {γ : V → Spin.Structure (Fin n)}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Γ : V → Spin.Structure (Fin m)}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {δ₀ : V → Act F m} {j₁ : V → Fin m}
local notation "Op" => Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)
variable {r₀ : Bool} {a₁ : Upper (Fin m)} {l₀ l₁ : List V} {I₀ I₁ : Set V}
  {Q Q' : FamilyOut F (Fin m)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
variable {a₂ : Spin.Structure (Fin m)} {S₀ S₁ : Finset V}
  {π₁ χ₂ p₂ s₂ : Fin m → ℤ}
variable {z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀}
open Circuit
variable {Y₀ : Type} [Fintype Y₀] [DecidableEq Y₀]
  {ε : Fin m ↪ Y₀} {slots : Slots V ε}
variable {ε₀ : Fin n ↪ Y₀} {slots₀ : Slots V ε₀}
variable {Λ : Set (Fin m)} {j₃ : Y₀} {K : Form F (Y₀ → F)}
  {g₀ : Fin m → F} {f₀ : Dual F (Y₀ → F)}
  {r₃ : Session F (Fin m)} {r₄ : ℕ → ℤ} {Δ : Set (Fin m)} {idx : ℕ}

theorem ClosedCuts.compare {A : Form F (Fin m → F)}
    (q : ClosedCuts e B Λ S₀)
    (z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀)
    (i : Isolated slots₀ B U D) (a : l₀.Nodup) (b : l₀.toFinset = S₀)
    (t : CutList l₁)
    (w : ∀ i ∈ Λ, ∀ j ∈ Λ, A.val (axis F i) (axis F j) = H.val (axis F i) (axis F j))
    {j k : Y₀}
    (f : j ∈ augmented e slots₀ Λ S₀) (g : k ∈ augmented e slots₀ Λ S₀) :
    (contactForm slots₀ B U D l₀ (Pad e A)).val (axis F j) (axis F k) =
      (contactForm slots₀ B U D l₁ (Pad e H)).val (axis F j) (axis F k) := by
  let M := stages slots₀ B U D
  let R := rollBack e slots₀ B U D
  change (M l₀).contact.val (axis F j) (axis F k) +
    A.val (R l₀ (axis F j)) (R l₀ (axis F k)) =
    (M l₁).contact.val (axis F j) (axis F k) +
    H.val (R l₁ (axis F j)) (R l₁ (axis F k))
  obtain ⟨u,v⟩ := q.read i a b t f
  have y := (q.read i a b t g).1
  rw [same_eval (q.roll z i a b f) (q.roll z i a b g) w]
  simp only [M,R,rollBack,LinearMap.comp_apply,u,v,y]

theorem signal_local {W : List Y₀} {K' : Form F (Y₀ → F)} {r : Set Y₀}
    {f g : Dual F (Y₀ → F)}
    (h : j₃ ∈ r) (p : ∀ i ∈ W, i ∈ r)
    (d : ∀ i ∈ r, ∀ j ∈ r, K.val (axis F i) (axis F j) = K'.val (axis F i) (axis F j))
    (u : ∀ i ∈ r, f (axis F i) = g (axis F i)) :
    signal K W f j₃ = signal K' W g j₃ := by
  have g₁ : OnAxes r (basisElt F j₃) := by
    have y := (OnAxes.unit (F:=F) (S:=r)).left h
    rwa [mul_one] at y
  have y := (WithinAxes.turning p).back (Set.Subset.refl _) g₁
  rw [signal,signal,rootFlip,rootFlip,LinearEquiv.trans_apply,
    LinearEquiv.trans_apply,pairing_apply,pairing_apply,y.form_eq d,(y.contract K').cut_eq u]

/-! Test a whole exposed branch, including the cut node itself. The two slots with a transported test work there as well. -/
theorem ClosedCuts.sample
    (q : ClosedCuts e B Λ S₀)
    (z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀)
    (ok : ∀ g, B.legal g (D g)) (a : l₀.Nodup) (b : l₀.toFinset = S₀)
    (t : CutList l₁) (slots : Slots V ε₀)
    (sp : Spin A₀) (one : A₀ 1 = 1)
    (w : ∀ i ∈ Λ, ∀ j ∈ Λ, (form A₀).val (axis F i) (axis F j) = H.val (axis F i) (axis F j))
    (u : Z₀.Nodup) (v : ∀ i ∈ Z₀, i ∈ Λ) (j : Fin m) :
    let W := Z₀.map (e.trans ε₀) ++ (slots.positions l₀).reverse
    W.Nodup ∧ Trial (e.trans ε₀) Λ ((chain z.base U₀ δ₀ l₀).trans A₀) j Z₀
      (contactForm slots B U D l₁ (Pad e H)) W
      ((tipForm A₀ j).comp (rollBack e slots B U D l₁)) := by
  let M := middle sp (vac_ne one)
  have r := z.compiled slots a ok (form A₀)
  have g := r.pushed Z₀ j M Λ
  rw [show assembled (form A₀) M = A₀ from assembled_eq sp one] at g
  have cover (i) (f : i ∈ Z₀.map (e.trans ε₀) ++ (slots.positions l₀).reverse) :
      i ∈ augmented e slots Λ S₀ := by
    rcases List.mem_append.mp f with m|m
    · obtain ⟨i,m',rfl⟩ := List.mem_map.mp m
      exact .inl ⟨i,v _ m',rfl⟩
    obtain ⟨k,h,d⟩ := slots.contains.mp (List.mem_reverse.mp m)
    exact .inr ⟨k,b ▸ List.mem_toFinset.mpr h,d⟩
  have h := isolate slots z.original.confined ok
  refine ⟨r.nodup u,?_⟩
  intro i f
  rw [g i f]
  apply signal_local (r:=augmented e slots Λ S₀) (.inl ⟨i,f,rfl⟩) cover
    (fun _ k _ y => q.compare z h a b t w k y)
  intro i s
  change tipForm A₀ j (rollBack e slots B U D l₀ (axis F i)) = _
  simp only [rollBack,LinearMap.comp_apply,(q.read h a b t s).1]

/-! The odd solver returns a single vector. Its restriction belongs to the exact projective line needed by the adaptive computation. -/
def Answered (ε : Fin m ↪ Y₀) (Λ : Set (Fin m)) (K : Form F (Y₀ → F))
    (Y : List Y₀) (f : Dual F (Y₀ → F)) (v : Fin m → F) :=
  KernelLine (oddMatrix K Y f) (oddVector K Y f) →
    ∃ z, oddMatrix K Y f *ᵥ z = 0 ∧ z ≠ 0 ∧
      ∀ i, v i = if i ∈ Λ then raised K Y f z (ε i) else 0

theorem Answered.apply {Y : List Y₀}
    (ans : Answered ε Λ K Y f₀ g₀)
    (h : Spin A₀) (t : Trial ε Λ A₀ a₀ Z₀ K Y f₀) (n : Y.Nodup)
    (c : Boundary a₀ W b₀) (loc : b₀ ∈ Λ)
    (v : vac (pivot A₀ Z₀ W 1) ≠ 0) (r : Remote (pivot A₀ Z₀ W) Λ) :
    Proportional g₀ (outCol (pivot A₀ Z₀ W) b₀) := by
  obtain ⟨line,p⟩ := t.kernel n c h v r loc
  obtain ⟨z,g,e,d⟩ := ans line
  obtain ⟨q,u,f⟩ := p z g e
  refine ⟨q,u,fun i => ?_⟩
  rw [d]
  split
  next a => exact f i a
  next a => rw [r.column a loc,mul_zero]

/-! At a current branch the test row is transported by the same transfer for all branches. -/
theorem Shelved.chain_spin (z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀)
    (l₀ : List V) : Spin (chain z.base U₀ δ₀ l₀) := by
  induction l₀ with
  | nil => exact fun t => ⟨t,fun _ => rfl⟩
  | cons g k ih =>
    exact ((z.loaded g).spin.chain (z.path g).proper.held.spin).chain ih

structure Question (e : Fin m ↪ Fin n) (slots : Slots V ε₀)
    (B : Base V n) (U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (D : V → Act F n) (l₁ : List V) (H : Form F (Fin m → F))
    (r₃ : Session F (Fin m)) (r₄ : ℕ → ℤ) (Δ : Set (Fin m))
    (idx : ℕ) (Λ : Set (Fin m)) (w d t : ℤ) (f : Dual F (Fin m → F)) : Prop where
  valid : idx < r₃.arg.1.1
  zone : ∀ i, r₃.group idx i ↔ i ∈ Λ
  time : r₃.duration idx = t
  price : r₃.target idx = w
  grade : r₄ idx = d
  request : ∀ (l : List V) (Z : List (Fin m)),
    l.Nodup → ClosedCuts e B Λ l.toFinset → Z.Nodup → Exactly Δ Λ Z →
    Answered (e.trans ε₀) Λ (contactForm slots B U D l₁ (Pad e H))
      (Z.map (e.trans ε₀) ++ (slots.positions l).reverse)
      (f.comp (rollBack e slots B U D l₁)) (r₃.input idx)

end Ledger

end NR53.Wedge.Spin.Deferred
