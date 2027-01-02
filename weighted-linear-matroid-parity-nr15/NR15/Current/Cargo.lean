import NR15.Current.Proof
import NR15.Cone.Capture
import NR15.Press.Counts
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Current

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}
open NR15.Cedar NR53.Branched.Restitch
variable {f g : Replace.Packet F} {Z : Set (Fin m)} {G : Set (Fin n)}
  {μ : Fin n → Prop} {φ : Fin m → Prop} {b₀ b₁ : ℕ} {θ : Bool}
  {R : Request F} {ν : Reprice.Task (Ordinary.Name p T) m}
variable {ν₀ : Reprice.Task (Ordinary.Name p S) m} {S₀ : Postorder.Split.Table}
set_option quotPrecheck false

open NR15.Cone NR15.Root.High.Logbook NR15.Mouth
variable {P P' : Scale} {k₀ : ℕ} {C : Matrix (Fin n) (Fin n) F}


open NR53.Phys.Bands
variable [NeZero n] [NeZero m] {V : Selection p}
def Cargo (n m : ℕ) (P P' : Scale) (f : Replace.Packet F) (g : Replace.Packet F) (k : ℕ) :=
  ∃ (e : Fin m ↪ Fin n) (X : Finset (Fin n)), X.card = 2*k ∧
    (∀ i, e i ∉ X → Balance.val P' i ≤ Balance.val P (e i)) ∧
    Slide P P' e f g ∧ Pine.Shape m g

local notation "D₀" => (revision n r p v l u x,f)
local notation "Y₀" => transition D₀
local notation "R₀" => request r p z v u Y₀
local notation "A₁" => refolded (copy R₀) S₀

set_option maxHeartbeats 1700000 in
theorem cargo (z₀ : Next P P' n m) (c : Masks u K T) (e₀ : Tight A w L J S K T)
    (b : Archived (layout τ) α q x θ f)
    (h : Holds A w L J S (layout τ) d v l x)
    (co : Restart.Colors τ x) (s₀ : Dark P (leafBits n x))
    (w₀ : Canopy.Sorted n f)
    (t : Placed ν ((layout τ).restrict e₀.sub) e (copy R₀).1 (copy R₀).2.1 (copy R₀).2.2)
    (d₁ : P'.2.1 = Contact.rows R₀) :
    Cargo n m P P' f (A₁).1.tape (J ∆ K).card := by
  obtain ⟨_,j,_⟩ := b.change h c e₀
  obtain ⟨o,y⟩ := Contact.holds h
  obtain ⟨B,p₀,j₀,_⟩ := o.pivot h.cost e₀
  have run := h.names.valid h.mask c o y e₀
  have enc : Flip.Encodes (R₀).2.1.1 B (hue (layout τ) (J ∆ K) T x) :=
    Flip.correct run p₀ j₀.alt
  have v₁ : Dark P' (hue (layout τ) (J ∆ K) T x ∘ e) := by
    intro i
    rw [d₁]
    exact (Cone.capture (R:=R₀) (S₀:=S₀) t enc).1.color i
  have v := (Cone.crop_map (R:=R₀) (S₀:=S₀) t j.1).1
  have d₀ : Outline n f (R₀).2.2 :=
    Outline.trans (g:=(compileJob D₀).1) ⟨rfl,fun _ _ => rfl,fun _ _ => rfl⟩
      (Outline.job (compileJob D₀))
  have u₀ := (show ((layout τ).order (J ∆ K)).Nodup from
    ((layout τ).fresh (J ∆ K) S).of_append_left)
  refine ⟨e,((layout τ).order (J ∆ K)).toFinset,?_,shade z₀ s₀ v₁ co,
    slide z₀ b h c e₀ s₀ v₁ d₀ v,v.shape (Canopy.Sorted.job (D:=compileJob D₀) w₀)⟩
  rw [List.toFinset_card_of_nodup u₀,Press.real_size]


end NR15.Current
