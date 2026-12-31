import NR53.WideLabTrialBlock
import NR53.WideLabTrialOutside

/-! Marked local output records with the guarantees on all previous and following slots. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect
open Roll Finset Matrix Skew Skew.Hubs Front Wedge Wedge.Spin Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r π : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q P₁ Q₁ : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable [DecidableEq F] {z : Layer F} {S : Set (Fin n)}
  {T : Fin n → FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F} {e : ℕ}

variable {κ : Archive F (Fin n)} {o : ℕ}

open Wedge.Recover Deferred
variable {p₀ : ℕ} {τ : Fin n → Fin p₀ → Prop}
    {q₀ : Tagged F (Fin n) (Fin p₀)}
    {π₀ : Fin n → ℤ}

set_option maxHeartbeats 1300000 in
theorem Lined.store
    (z : Lined κ root π s j d L A v t)
    (odd : ∀ i, s i % 2 = 1) (a : j ∈ L)
    (info : d.Inside s j L (forget q₀))
    (w : Children A root j L d u v)
    (h : ∀ i ∈ L, d.price i = p i)
    (f : Realizes (stretch p j 1) s (forget q₀) (stars F j L))
    (g : Credentials.Certified τ L A u q₀) :
    ∃ α U o, Crop.StoredCard (Probe κ π s A) o τ q₀ L j π p s α U ∧
      Stamp κ o root L j α ∧ Limits κ o (o+α.nodes) L ∧ Samples L U u A := by
  obtain ⟨o,α,Q,U,b,y,q,l,c,lim,x⟩ := z
  have tr := q.taped
  have k := tr.built
  have b₀ := Taped.adjust tr (π':=π) (q:=p) (t:=s) odd
    (fun i t => ⟨rfl,h i (b ▸ t),rfl⟩)
  have e := at_price info h
  have r := at_pin info h a
  have old := relation k b l info
  have par : Parallel (Spin.installed Q p (wall d L) j (vector j d L)) (forget q₀) :=
    fun w x => (installed_raw w x).trans (old w x).symm
  have u₀ := earlier_span odd e r (show (0:ℤ)<1 by decide) b₀.built.good.sound old f
  have h₀ := installed_valid odd e r b₀.built.good.sound u₀ (show (0:ℤ)<1 by decide)
  have sample := local_sample w info c a
  have small : ∀ i ∉ L, vector j d L i = 0 := fun i m => ite_eq_right m
  have off : ∀ i ∉ L, (wall d L).val (axis F i) = 0 := fun _ m => wall_miss m
  have pin := pinned info a
  have alone := isolated (h:=pin) a off small
  have tag := x U
  refine ⟨α,_,o,⟨b,⟨Q,U,_,_,pin,b₀,e,r,off,small,rfl,h₀,?_⟩⟩,
    ⟨b,y,tag.valid,tag.pin,tag.area⟩,lim,sample⟩
  intro b'₀ B₀ G J a b' ev nz
  exact Credentials.issued g b₀.built b h₀ f par alone sample ev nz

end NR53.Phys.Reader.Collect
