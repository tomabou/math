import NR15.Tier.SpRapid

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil

open Matrix Finset Skew Skew.Hubs Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Phys.Reader.Collect.ByOwner Branched Branched.Refill
open Ordinary Phase NR53.Repair.Actual.Forest
open Postorder Postorder.Split Contacts.Remap Observed
open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
open NR15 NR15.Radius
variable {F : Type} [Field F] [DecidableEq F] {r h n m l o j d W : ℕ}
  {T : Selection r}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {O : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i k : Fin n}
variable [NeZero n] {solver : Sparse.Input F → Sparse.Stage F}
  {issuer : Issuer F} {op : Sparse.Diagonal F}

open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Reel NR15.Log NR15.Shoal
open NR53.Phys.Reader.Collect.Balance

variable {ι : Type*} {δ : ℝ}
  {a₀ b₀ h₀ n₀ t₀ k₀ W₀ : ι → ℕ}
  {T₀ : ι → ℝ}

variable {root f : Fin n → Fin n} {σ π₀ : Fin n → ℤ} {X : Set (Fin n)}
  {mates : Mem ℕ} {b c : Bool}

variable {p₀ : Fin n → ℤ} {L : Set (Fin n)}
  {h₁ : Fin n → Pile F} {μ : Mem Bool}

variable {J : Matrix (Fin n) (Fin n) F} {fees inc : Mem ℤ}

variable {file : Refill.File F} {pin : Fin n → Fin n}
  {G₀ : Fin n → FamilyOut F (Fin n)} {R : ℕ} {Z : Grid F} {out : Rescan.Renew.Raise.Done F}

variable {J₀ : Matrix (Fin n) (Fin n) F}
open Branched.Rescan.Renew

variable {D₀ D₁ : Matrix (Fin n) (Fin n) F} {Y₀ Y₁ : FamilyOut F (Fin n)} {W' : (Fin n → F) →ₗ[F] (Fin n → F)}


open Branched.Rescan.Period
variable {z' : Cabinet F}


variable {K' : Matrix (Fin n) (Fin n) F}

variable {b' : ℕ} {book : Layout b' T n} {τ : Account n}

variable {w : Review.Data F}

variable {ν : Fin n → Prop} {V₁ V₂ : Matrix (Fin n) (Fin n) F}

open Branched.Reduce Branched.Reduce.Peel Branched.Restitch Phys.Bands
variable {I : Type} [Fintype I] {ν₀ : Reprice.Task I n}


theorem masked_licensed (a : Extracted z μ X root J M α Y A)
    (e : ∀ i ∈ X, leafPrice n z i = x.2 i.val)
    (b : readColors n x = shade n z) (d₀ : α.uniform (shades n x))
    (u : d ≤ n) (c : readColors n x = rowBits n d)
    (w : respects (Recording.label ν₀) α) :
    Restart.Licensed (stageJob n x (bundle z μ)) (Equiv.refl (Fin n)) (shades n x) [] := by
  have k := masked_prep a e b d₀
  have t : shades n x = tones n d := congrArg Branched.signs c
  have v : Branched.signs (shade n z) = shades n x := congrArg Branched.signs b.symm
  rw [← v] at d₀
  obtain ⟨q,R,B,D,_,y,_,_,j,_⟩ := a.normalize d₀ e
  rw [v,t] at y
  rw [← a.zone] at j
  let labels := padAxes (fun i => (Recording.label ν₀ i).val) 0
  obtain ⟨g,l⟩ := masked_rules (x:=x) y a.count j u w (labels:=labels) (fun i => pad_axis _ _ i)
  let f := Function.Embedding.refl (Fin n)
  let file := page n d labels x.2 (Retie.next n (bundle z μ) x.2) g
  have s : Crop.Slots f ((stageJob n x (bundle z μ)).next (Equiv.refl (Fin n)))
      (Refill.tag file n) :=
    ⟨rfl,fun _ _ _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ t => t,
      fun _ _ _ => rfl⟩
  have c₀ := Restitch.traced k s (fun i _ => ⟨i,rfl⟩) (by
    intro i _
    change tones n d i = Restitch.sideAt [] (shades n x) i
    rw [t]
    simp [Restitch.sideAt,onSide]) l
  refine ⟨_,_,_,_,_,_,_,_,k,?_⟩
  intro Y v cut len lag y w
  exact c₀.reuses k y (w.broad k y)

theorem masked_permit (t : LotInput n d h z μ x labels mates inc X root f J C)
    (a : Extracted z μ X root J M α Y A)
    (c : readColors n x = rowBits n d) (w : ∀ i ∈ X, root i = Recording.label ν₀ i)
    (q : Economy n x.1.2.1 (bundle z μ)) :
    Manifest n d z μ x := by
  obtain ⟨p,book,r⟩ := t.region.catalog
  have l := r.aligned a.zone a.restricted_real
  have s : α.uniform (shades n x) := by
    rw [show shades n x = tones n d from congrArg Branched.signs c]
    exact Forest.uniform (r.twin t.twin) l.zone.subset l.closed
  have v : respects (Recording.label ν₀) α := by
    have m {β : Spin.Structure (Fin n)} (k : β.zone ⊆ X) (u : respects root β) :
        respects (Recording.label ν₀) β := by
      induction β with
      | void => trivial
      | pair i j =>
        change Recording.label _ _ = Recording.label _ _
        rw [← w i (k (by simp [Structure.zone])),← w j (k (by simp [Structure.zone]))]
        exact u
      | merge _ _ d e =>
        exact ⟨d (Set.subset_union_left.trans k) u.1,e (Set.subset_union_right.trans k) u.2⟩
      | stretchBy _ _ t => exact t k u
    exact m a.zone.subset a.restricted_real
  have p₀ := masked_licensed a t.before (c.trans t.colors.symm) s t.bound c v
  letI : NeZero (stageJob n x (bundle z μ)).width := (inferInstance : NeZero n)
  exact ⟨⟨q.compact,q.distinct⟩,⟨p₀,q.compact,mask_pad (congrArg Prod.fst t.size)⟩,c⟩

end NR53.Repair.Actual.Middle.Veil
