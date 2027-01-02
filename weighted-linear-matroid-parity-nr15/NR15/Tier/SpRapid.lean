import NR15.Tier.SoCut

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


def dark (z : Cabinet F) (μ : Mem Bool) : Cabinet F := (z.1,(mask z μ).2.2)

theorem dark_layer (z : Cabinet F) (μ : Mem Bool) : Roll.layer (dark z μ) = mask z μ := rfl

theorem masked_good (q : (Repair.printed z).1.1 = n) (e : Proper n z)
    (v : Region X root f (currentPin n z))
    (t : Roots root (currentPin n z) (shade n z) (evalAt n z.1.1.1.2) (piles n z) K M)
    (u : Marked X μ) (s : Sums (piles n z)) :
    Collect.Rapid.Good n (mask z μ) := by
  obtain ⟨Y,a⟩ := t.shelfFamily
  have c := masked q e v t.fixed u
  refine ⟨?_,_,_,_,_,Y,_,leafPrice n z,c,fun _ h => a _ h.2,?_⟩
  · intro i
    have b : i.val < (Roll.layer z).1.1.1 := i.isLt.trans_eq q.symm
    dsimp only [mask]
    rw [tab_in _ _ b]
    split
    · exact s _
    exact fun _ h => (Nat.not_lt_zero _ h).elim
  intro k _ i w
  rw [leafPrice,startPrices,show currentPin n z i = k from w]
  exact ⟨t.valid _,rfl⟩

theorem mask_pad (q : (Repair.printed z).1.1 = n) :
    Peel.Padded n (bundle z μ) := by
  have w := Peel.initial_pad (deposit (dark z μ))
  change Peel.Padded (Repair.printed z).1.1 (bundle z μ) at w
  rwa [q] at w

theorem masked_prep (a : Extracted z μ X root J M α Y A)
    (e : ∀ i ∈ X, leafPrice n z i = x.2 i.val)
    (b : readColors n x = shade n z) (d : α.uniform (shades n x)) :
    Postorder.Prepared (stageJob n x (bundle z μ)) (Equiv.refl (Fin n)) false α
      (leafValues n x) (evalAt n z.1.1.1.2) (shades n x) Y A (silent F n) [] [] := by
  have c : shades n x = Branched.signs (shade n z) := congrArg _ b
  have k := a.kept.adjust (π':=leafValues n x) (q:=evalAt n z.1.1.1.2) (t:=shades n x)
    (Branched.sign_odd _) (fun i h => ⟨e _ (a.zone ▸ h),rfl,congrFun c.symm i⟩)
  refine ⟨k,a.count,?_,Retie.sign_odd _,d,silent_legal,silent_blank,Retie.closed_empty _,.nil,
    fun i h => False.elim (List.not_mem_nil h),.nil,fun i h => False.elim (List.not_mem_nil h),
    by simp,?_⟩
  · refine ⟨fun _ => rfl,?_,?_⟩
    · intro i
      exact iff_of_false Bool.false_ne_true List.not_mem_nil
    intro i h
    exact False.elim (List.not_mem_nil h)
  intro x _
  funext i
  exact False.elim (List.not_mem_nil i.property)

theorem masked_rules (k : Kept (orderTag n κ).Known true 0 α (leafValues n x) Q
    (tones n d) Y B) (e : κ.1 = α.nodes)
    (p : Played (orderTag n κ) α.zone (leafValues n x))
    (u : d ≤ n) (w : respects (Recording.label ν₀) α)
    (lab : ∀ i, labels i.val = (Recording.label ν₀ i).val) :
    ∃ bks, ∀ j < κ.1, Restitch.FollowsAt (page n d labels x.2 κ bks) n j := by
  let H := silent F n
  let y := page n d labels x.2 κ (memo n d κ (forestForm H B))
  let f := Function.Embedding.refl (Fin n)
  have s : Crop.Slots f (orderTag n κ) (Refill.tag y n) :=
    ⟨rfl,fun _ _ _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ t => t,
      fun _ _ _ => rfl⟩
  have t := p.ordering (x:=y) s (fun i _ => ⟨i,rfl⟩) (fun i _ => rfl)
  have z := Retie.setup (τ:=ν₀) (y:=y) rfl u lab t.priority
  obtain ⟨γ,T',r,l,q,_⟩ := (open_memo (a:=d) (labels:=labels) (fees:=x.2) k e silent_blank).orient
    (Actual.paired k.taped.built w) (Retie.sign_odd _)
  refine ⟨memo n d κ (forestForm H B),?_⟩
  intro j h
  apply Restitch.all_rules z q (Retie.name_all l) (fun _ _ => rfl) (fun _ _ => rfl)
    (by intro _ c;omega) j (Nat.zero_le j)
  rw [zero_add,r.nodes,← e]
  exact h

end NR53.Repair.Actual.Middle.Veil
