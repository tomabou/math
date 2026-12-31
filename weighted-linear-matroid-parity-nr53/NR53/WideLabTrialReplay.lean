import NR53.WideLabTrialUnique
import NR53.WideLabTrialRestrict
import NR53.WideLabLedgerTruncate

/-! Recover a delayed boundary with all strict descendants read from the original physical packet. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Crop
open Matrix Finset Module Skew
open scoped Classical
variable {F I J : Type} [Field F]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {e : J ↪ I}
  {i j k : J} {a b : I} {L : Set I} {M : Set J} {r : Bool} {w d l : ℤ}
  {p s π u t q : I → ℤ} {v : I → F} {h : v (e j) = 1}
  {H A K : Form F (I → F)} {P₀ P₁ : FamilyOut F I} {Q₀ Q₁ : FamilyOut F J}
  {B B' : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {G G' : Ext F (J → F) ≃ₗ[F] Ext F (J → F)}
  {α β : Structure I} {α' β' : Structure J}
  {x y : Ext F (I → F)} {z z' : Ext F (J → F)}
  {κ : Archive F I} {φ : Archive F J} {o m : ℕ}
local notation "V" => I → F
local notation "W" => J → F
local notation "D" => Ext F (I → F)
local notation "E" => Ext F (J → F)

variable {check : Check F J} {whereAt : ℕ → ℕ} {idx : ℕ}

open Deferred Wedge.Recover
variable {V₀ R₀ : Type} [Fintype V₀] [DecidableEq V₀] [DecidableEq R₀]
  {τ : I → R₀ → Prop} {Θ : V₀ → Tagged F I R₀} {j₀ : V₀}
  {S₀ : Set V₀} {J₀ : Finset R₀} {X : List I} {Y : List J} {Δ : Set I}

variable {T : Tagged F I R₀} {D₀ D₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {E₀ E₁ : Ext F (J → F) ≃ₗ[F] Ext F (J → F)}

variable [DecidableEq F] {σ : Session F J} {grades : ℕ → ℤ} {Δ₀ : Set J}
structure StoredCard (check : Check F I) (o : ℕ) (τ : I → R₀ → Prop) (T : Tagged F I R₀) (L : Set I) (a : I)
    (π p s : I → ℤ) (α : Structure I) (B : D ≃ₗ[F] D) : Prop where
  zone : α.zone = L
  hidden : ∃ (P : FamilyOut F I) (U : D ≃ₗ[F] D) (A : Form F V) (v : V) (h : v a = 1),
    Taped check false o α π p s P U ∧ Legal p s A ∧ Allowed p s a v ∧
    (∀ i ∉ L, A.val (axis F i) = 0) ∧ (∀ i ∉ L, v i = 0) ∧
    B = U.trans (liftAt A a v h) ∧
    Realizes (stretch p a 1) s (installed P p A a v) (stars F a L) ∧
    ∀ b B₀ G J x y, send (T J) p s a b B₀ G 0 0 x y → y ≠ 0 →
      send (installed P p A a v) p s a b B₀ G 0 0 x y ∧
      ∃ X, Origin L (footprint τ J) (B.trans B₀) x X

set_option maxHeartbeats 1550000 in
theorem StoredCard.replay {slot : ℕ}
    (c : StoredCard (LiftRead e whereAt (LocalRead σ grades Δ₀)) slot τ T L (e i) π p s α B)
    (u : L ⊆ Set.range e) (o : ∀ i, s i % 2 = 1)
    (t : Tracks e D₀ E₀) (t' : Tracks e D₁ E₁)
    (m : Held (e ⁻¹' L) (p ∘ e) (s ∘ e) i j E₀ E₁)
    (z : Θ j₀ = fun J => send (T J) p s (e i) (e j) D₀ D₁)
    (pos : 0 < l) (offsets : ∀ r < α.nodes, whereAt (slot+r) = idx+r)
    (size : Frame e α α') (rep : Tracks e B G)
    (req : Redo σ grades Δ₀ (idx+α'.nodes) α'.zone
      (edge i j (p ∘ e) j) (edge i j (s ∘ e) j) l j (G.trans E₀)) :
    let v := stretch (edge i j (p ∘ e)) j l
    let d := edge i j (s ∘ e)
    Booked σ grades Δ₀ idx (τ ∘ e) (takeTags e Θ) {j₀} (.stretchBy l α') α'.zone
      (π ∘ e) (s ∘ e) v d (gap i j (p ∘ e)) (gap i j (s ∘ e)) (leaf F v d j α'.zone)
      (.refl _ _) (G.trans E₀) := by
  obtain ⟨rfl,P,A₀,Z,v,pin,h,g,a,off,small,rfl,r,source⟩ := c
  have place : Located (installed P p Z (e i) v) α.zone := by
    rintro w b _ _ ⟨x,y,v',rfl,_⟩
    exact (isolated (h:=pin) m.initial off small).inside (Set.Subset.refl _) (h.built.good.located v')
  obtain ⟨β',Q,H₀,f,b,rel,w⟩ := restrict_taped h u o offsets
  have o' : ∀ i, (s ∘ e) i % 2 = 1 := fun i => o (e i)
  have tr := w.chain (travel e Z i v pin)
  have n := rel.raise u o g a b.built.good.sound (show (0:ℤ) < 1 by decide) r
  have u' : Allowed (p ∘ e) (s ∘ e) i (v ∘ e) := fun i k => a (e i) k
  have n' := n
  rw [f.zone] at n' m
  have alone := isolated (h:=show (v ∘ e) i = 1 from pin) m.initial
    (f.off off) (fun _ q => small _ (f.mem.not.mp q))
  obtain rfl := f.same size
  obtain rfl := tr.same rep
  refine Booked.cut m o' pos b (legal e g) u' alone n' ?_ req
  rintro J _ _ ⟨x,y,k,rfl,rfl⟩ nz
  rw [z] at k
  obtain ⟨q,_,z⟩ := source _ _ _ _ _ _ k (fun r => nz (by rw [r,map_zero]))
  have word := transfer_origin u (tr.chain t) z
  rw [f.zone] at word
  exact ⟨transfer_send u r n place (rel.next p Z i v) t t' q nz,word⟩

end NR53.Wedge.Spin.Crop
