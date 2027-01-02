import NR15.Tier.TxSlots
import NR15.Tier.SzGlass
import NR15.Tier.SrOrder
import NR53.RestitchSetup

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

open Phys.Reader.Collect.Splitter Postorder.Split.Pages Postorder.Split.Pages.Compressed
variable {L₀ : Roll.Layer F} {U : ℝ}

variable {y₀ : ι → Roll.Layer F} {x₀ : ι → Tableau F}
  {N₀ H₀ D₂ : ι → ℕ} [∀ i, NeZero (n₀ i)]

variable {N H : ℕ}

variable {z₀ : ι → Cabinet F} {u₀ : ι → Mem Bool} {l₀ m₀ : ι → Mem ℕ}
  {f₀ : ι → Mem ℤ} {d₀ : ι → ℕ}

open NR15.Root NR15.Flag Spin.Deferred.Nested

variable {b'' : ℕ} {allBook : Layout b'' (∅ : Selection 0) n}
  {rt f' : Fin n → Fin n}

theorem Lot.complement (v : Lot X root f) (h : Even n) :
    ∃ u : Fin n → Fin n, Function.Involutive u ∧ (∀ i, u i ≠ i) ∧ ∀ i ∈ X, u i = f i := by
  obtain ⟨p,B,m⟩ := v.catalog
  have sur : Fintype.card {i : Fin n // i ∈ X} = p * 2 := by
    let g := fun y : Fin p × Bool => (⟨B.leg y,m.inside _ _⟩ : {i // i ∈ X})
    have t : Function.Bijective g := by
      refine ⟨fun _ _ a => B.pair (congrArg Subtype.val a),?_⟩
      rintro ⟨i,u⟩
      rw [m.zone] at u
      obtain ⟨j,e⟩ := u
      exact ⟨j,Subtype.ext e⟩
    rw [Fintype.card_congr (Equiv.ofBijective g t).symm]
    simp
  obtain ⟨k,e⟩ := h
  let Y := {i : Fin n // i ∉ X}
  have cnt : Fintype.card Y = Fintype.card (Fin (k-p) × Bool) := by
    unfold Y
    rw [Fintype.card_subtype_compl,sur]
    simp;omega
  let a := Fintype.equivOfCardEq cnt
  let g : Y → Y := fun i => a.symm ((a i).1,!(a i).2)
  have g₂ : Function.Involutive g := by
    intro i
    simp [g]
  have g₁ (i : Y) : g i ≠ i := by
    intro t
    have a' := congrArg Prod.snd (congrArg a t)
    simp [g] at a'
  let u := fun i : Fin n => if t : i ∈ X then f i else (g ⟨i,t⟩).val
  refine ⟨u,?_,?_,fun i t => dite_eq_left t⟩
  · intro i
    by_cases t : i ∈ X
    · rw [show u i = f i from dite_eq_left t, show u (f i) = f (f i) from dite_eq_left (v.both i t)]
      exact v.invol i t
    let j : Y := ⟨i,t⟩
    rw [show u i = (g j).val from dite_eq_right t,
      show u (g j).val = (g (g j)).val from dite_eq_right (g j).property,g₂]
  intro i
  by_cases t : i ∈ X
  · rw [show u i = f i from dite_eq_left t]
    exact v.fresh _ t
  rw [show u i = (g ⟨i,t⟩).val from dite_eq_right t]
  exact fun h => g₁ _ (Subtype.ext h)

theorem Lot.enlarge (v : Lot X root f) (h : Even n) :
    ∃ (r t : Fin n → Fin n), Lot Set.univ r t ∧ (∀ i ∈ X, r i = root i) := by
  obtain ⟨u,m,b,t⟩ := v.complement h
  have perm (i : Fin n) : u i ∈ X ↔ i ∈ X := by
    have o (i) (j : i ∈ X) : u i ∈ X := (t _ j).symm ▸ v.both _ j
    exact ⟨fun j => (m i) ▸ o _ j,o i⟩
  let r := fun i : Fin n => if i ∈ X then root i else min i (u i)
  have inX (i : Fin n) (m₀ : i ∈ X) : r i = root i := ite_eq_left m₀
  have out (i : Fin n) (m₀ : i ∉ X) : r i = min i (u i) := ite_eq_right m₀
  have choice (i : Fin n) : r i = i ∨ r i = u i := by
    by_cases w : i ∈ X
    · rw [inX _ w,t _ w]
      exact (v.same _ w _ (v.label _ w) (v.idemp _ w).symm).imp Eq.symm Eq.symm
    rw [out _ w]
    exact min_choice _ _
  have same (i) : r (u i) = r i := by
    by_cases w : i ∈ X
    · rw [inX _ ((perm _).mpr w),inX _ w,t i w,v.tied _ w]
    rw [out _ ((perm _).not.mpr w),out _ w,m i,min_comm]
  refine ⟨r,u,⟨fun _ _ => trivial,fun i _ => b i,fun i _ => m i,fun _ _ => trivial,
    fun i _ => same i,?_,?_⟩,inX⟩
  · intro i _ j _ e
    rcases choice i with y|y <;> rcases choice j with z|z <;> rw [y,z] at e
    · exact .inl e
    · exact .inr (by rw [e,m])
    · exact .inr e
    exact .inl (m.injective e)
  intro i _
  rcases choice i with y|y
  · exact congrArg r y
  exact (congrArg r y).trans (same _)

end NR53.Repair.Actual.Middle.Veil
end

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

open Phys.Reader.Collect.Splitter Postorder.Split.Pages Postorder.Split.Pages.Compressed
variable {L₀ : Roll.Layer F} {U : ℝ}

variable {y₀ : ι → Roll.Layer F} {x₀ : ι → Tableau F}
  {N₀ H₀ D₂ : ι → ℕ} [∀ i, NeZero (n₀ i)]

variable {N H : ℕ}

variable {z₀ : ι → Cabinet F} {u₀ : ι → Mem Bool} {l₀ m₀ : ι → Mem ℕ}
  {f₀ : ι → Mem ℤ} {d₀ : ι → ℕ}

open NR15.Root NR15.Flag Spin.Deferred.Nested

variable {b'' : ℕ} {allBook : Layout b'' (∅ : Selection 0) n}
  {rt f' : Fin n → Fin n}

def addressOf (rt : Fin n → Fin n) (i : ℕ) := if l : i < n then (rt ⟨i,l⟩).val else 0

theorem addressOf_at (rt : Fin n → Fin n) (i : Fin n) :
    addressOf rt i.val = (rt i).val := dite_eq_left i.isLt

def tipOf {p₁ r₁ : ℕ} {U₁ : Selection r₁} (book : Layout p₁ U₁ n) (i : ℕ) := if l : i < p₁ then (book.leg (⟨i,l⟩,false)).val else 0

theorem tip_at (k : Fin b'') : tipOf allBook k.val = (allBook.leg (k,false)).val :=
  dite_eq_left k.isLt

theorem Catalog.all (a : Catalog Set.univ rt f' allBook) :
    Function.Surjective allBook.leg := by
  intro i
  rw [← Set.mem_range,← a.zone]
  trivial

theorem Catalog.restitch (u : Catalog Set.univ rt f' allBook) (v : Lot Set.univ rt f')
    (s : file.width = n) (b : file.rows ≤ n)
    (nms : ∀ i : Fin n, file.root i.val = (rt i).val) (h : Restitch.Priority file n) :
    Restitch.Setup file b'' (tipOf allBook) rt := by
  have t := Fintype.card_congr (Equiv.ofBijective allBook.leg ⟨allBook.pair,u.all⟩)
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at t
  refine ⟨s,b,by omega,by omega,nms,?_,fun _ => v.idemp _ trivial,?_,?_,h⟩
  · have e : restricted Set.univ rt = rt := by ext; simp [restricted]
    rw [← e];exact v.binary
  · intro i g
    exact ⟨f' i,(v.tied _ trivial).trans g,v.fresh _ trivial⟩
  have k (i : Fin b'') :
      file.root (tipOf allBook i.val) = (allBook.leg (i,true)).val := by
    rw [tip_at,nms,u.head]
  intro i j h
  have e := allBook.pair (Fin.ext ((k i).symm.trans (h.trans (k j))))
  exact congrArg Prod.fst e

theorem Catalog.restitch_pairs (u : Catalog Set.univ rt f' allBook)
    (v : Catalog X root f book) (e : ∀ i ∈ X, rt i = root i)
    (g : β.Pairs (OrdLeg book)) :
    β.Pairs (Restitch.leafTag (fun _ _ => True) rt (tipOf allBook) (p:=b'')) := by
  induction β with
  | void => trivial
  | pair i j =>
    obtain ⟨k,a,b⟩ := (show OrdLeg book i j from g)
    have y : rt j = i := by rw [b,e _ (v.inside _ _),v.head,← a]
    refine ⟨by rw [a,e _ (v.inside _ _),v.head],y,?_⟩
    obtain ⟨⟨l,b'⟩,h⟩ := u.all j
    cases b'
    · exact ⟨l,by rw [tip_at,h],trivial⟩
    have z : rt j = j := by rw [← h,u.head]
    have bad : true = false := congrArg Prod.snd
      (book.pair (a.symm.trans (y.symm.trans (z.trans b))))
    contradiction
  | merge _ _ s r => exact ⟨s g.1,r g.2⟩
  | stretchBy _ _ h => exact h g

end NR53.Repair.Actual.Middle.Veil
end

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

open Phys.Reader.Collect.Splitter Postorder.Split.Pages Postorder.Split.Pages.Compressed
variable {L₀ : Roll.Layer F} {U : ℝ}

variable {y₀ : ι → Roll.Layer F} {x₀ : ι → Tableau F}
  {N₀ H₀ D₂ : ι → ℕ} [∀ i, NeZero (n₀ i)]

variable {N H : ℕ}

variable {z₀ : ι → Cabinet F} {u₀ : ι → Mem Bool} {l₀ m₀ : ι → Mem ℕ}
  {f₀ : ι → Mem ℤ} {d₀ : ι → ℕ}

open NR15.Root NR15.Flag Spin.Deferred.Nested

variable {b'' : ℕ} {allBook : Layout b'' (∅ : Selection 0) n}
  {rt f' : Fin n → Fin n}

variable {file' : Refill.File F} {t' : ℕ}

theorem same_price (h : file.tape = file'.tape) (e : file.table.2 = file'.table.2)
    (i : Fin n) (k : ℕ) : file.price n k i = file'.price n k i := by
  induction k with
  | zero =>
    change file.table.2 _ = file'.table.2 _
    rw [e]
  | succ k ih =>
    change (file.write i.val k (file.cell i.val k)).2.1 =
      (file'.write i.val k (file'.cell i.val k)).2.1
    have u : file.flags = file'.flags := congrArg (fun x => x.2.1.2) h
    unfold Refill.File.price at ih
    simp only [Refill.File.write,u]
    split <;> simp only [ih]

theorem same_favored (h : file.tape = file'.tape)
    (i : Fin n) (k : ℕ) : favored file n i k ↔ favored file' n i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have u : file.flags = file'.flags := congrArg (fun x => x.2.1.2) h
    have t : Selected file n k = Selected file' n k := by unfold Selected Refill.tag;rw [h]
    simp only [favored,u,ih,t]

theorem same_extent (h : file.tape = file'.tape)
    (i : Fin n) (k : ℕ) : Restitch.extent file n i k = Restitch.extent file' n i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have t : Selected file n k = Selected file' n k := by unfold Selected Refill.tag;rw [h]
    simp only [Restitch.extent,ih,t]

theorem same_priority (h : file.tape = file'.tape) (e : file.table.2 = file'.table.2)
    (v : Restitch.Priority file n) : Restitch.Priority file' n := by
  intro o l j m i y w q b r
  have u : file.flags = file'.flags := congrArg (fun x => x.2.1.2) h
  have t : file.vectors = file'.vectors := congrArg (fun x => x.2.2) h
  apply (same_favored h j o).mp
  apply v o (l.trans_eq (congrArg Prod.fst h.symm)) j (u.symm ▸ m) i
  · rwa [Refill.Selected,Refill.tag,h]
  · exact (same_favored h i o).mpr w
  · rwa [same_price h e,same_price h e]
  · rwa [t]
  rwa [same_extent h,same_extent h]

theorem ledger_priority (s : Restitch.Priority (Glue.plain n out.1 out.2.1) n)
    (d : ℕ) (labels : Mem ℕ) :
    Restitch.Priority (ledger n d labels out) n :=
  same_priority (file:=Glue.plain n out.1 out.2.1) rfl rfl s

theorem Supply.priority (u : Supply w book α C P A)
    (iss : Issuer F) (g : HotSolves solver)
    (rank : Restitch.Ordering w.file n (Glue.order w.file n))
    (first : Glue.RowFirst n w.lit) (labels : Mem ℕ) :
    Restitch.Priority (ledger n d labels (jobOut solver w)) n :=
  ledger_priority (out:=jobOut solver w) (n:=n) (u.ready.hot_ordered iss g first rank).priority _ _

theorem from_bands (u : Bands.Tree side h₁ X i) : Tier 0 side h₁ X i := by
  induction u with
  | flat a b c => exact .flat a b c
  | more a b c d _ t ih => exact .more a b c d ih (fun k _ _ => t k)

end NR53.Repair.Actual.Middle.Veil
end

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

open Phys.Reader.Collect.Splitter Postorder.Split.Pages Postorder.Split.Pages.Compressed
variable {L₀ : Roll.Layer F} {U : ℝ}

variable {y₀ : ι → Roll.Layer F} {x₀ : ι → Tableau F}
  {N₀ H₀ D₂ : ι → ℕ} [∀ i, NeZero (n₀ i)]

variable {N H : ℕ}

variable {z₀ : ι → Cabinet F} {u₀ : ι → Mem Bool} {l₀ m₀ : ι → Mem ℕ}
  {f₀ : ι → Mem ℤ} {d₀ : ι → ℕ}

open NR15.Root NR15.Flag Spin.Deferred.Nested

variable {b'' : ℕ} {allBook : Layout b'' (∅ : Selection 0) n}
  {rt f' : Fin n → Fin n}

variable {file' : Refill.File F} {t' : ℕ}

theorem change_seed (b : file.1 = file'.1) (a : file.root i.val = file'.root i.val)
    (j : ℕ) : file.cell i.val j = file'.cell i.val j := by
  obtain ⟨x,r⟩ := file
  obtain ⟨y,t⟩ := file'
  change x = y at b
  subst y
  change r i.val = t i.val at a
  have k : Refill.File.seed (x,r) i.val = Refill.File.seed (x,t) i.val := by
    exact congrArg (fun z => (z,x.1.2.1.2 i.val,blankPile F)) a
  unfold Refill.File.cell
  rw [k]
  rfl

def Banded (file : Refill.File F) (X : Set (Fin n)) (f : Fin n → Fin n) : Prop :=
  ∀ i ∈ X, f i = i →
    Bands.Tree (rowBits n file.rows) (file.pile n file.count) (part f i) i

theorem LocalFolio.grouped (s : LocalFolio file β X root π P B J pin G₀)
    (t : γ.zone = X)
    {Y' : Fin n → Recover.Tagged F (Fin n) (Fin b'')}
    {ρ : Fin n → Fin b'' → Prop} {tip : Mem ℕ}
    (v : Restitch.Station file' ρ tip rt file'.count γ P Y g Y')
    (b : file.1 = file'.1) (a : ∀ i ∈ X, file.root i.val = file'.root i.val) :
    Banded file X pin := by
  have c : file.count = file'.count := congrArg (fun x => x.1.2.2.1) b
  have d : rowBits n file.rows = rowBits n file'.rows := congrArg (fun x => rowBits n x.1.1) b
  have y (i : Fin n) (h : i ∈ X) :
      file.cell i.val file.count = file'.cell i.val file'.count := by
    rw [c];exact change_seed b (a i h) _
  have z (i : Fin n) (h : i ∈ X) : pin i = g i := by
    have w := ((s.at_pin (s.inside h).1 (s.inside h).2).live i rfl).head
    rw [y i h] at w
    exact Fin.ext (w.symm.trans (v.live (t ▸ h)).head)
  intro i h e
  have e' := (z _ h).symm.trans e
  have m : i ∈ centers g γ.zone := ⟨t ▸ h,e'⟩
  have r : part pin i = part g i := by
    ext j
    change pin j = i ↔ g j = i
    constructor
    · intro b
      exact (z _ (s.on_part h e b)).symm.trans b
    intro b
    exact (z _ (t ▸ v.split.closed m b)).trans b
  rw [d,r]
  exact (v.part i m).bands.change (fun j f => .inl (by
    unfold Refill.File.pile
    exact congrArg (fun y : Refill.Cell F => y.2.2.2) (y j (t ▸ v.split.closed m f)).symm))

theorem Patched.sums (p : Patched n X z file P pin z') (m : Sums (piles n z)) :
    Sums (piles n z') := by
  intro i
  by_cases t : i ∈ X
  · rw [(p.active i t).2.2]
    exact sums_write file _ _
  rw [(p.other i t).2.2]; exact m i

theorem Patched.layered (p : Patched n X z file P pin z')
    (s : LocalFolio file β X root π P B J pin G₀)
    (w : Region X root f (currentPin n z))
    (e : shade n z = rowBits n file.rows)
    (a : Layered n z) (m : Banded file X pin) : Layered n z' := by
  intro i
  change Tier 0 (shade n z') (piles n z') (part (currentPin n z') (currentPin n z' i))
    (currentPin n z' i)
  rw [p.shade_eq]
  by_cases h : i ∈ X
  · have u := (s.inside h).1
    have v := (s.inside h).2
    rw [p.on_pin h,p.live_part s w u ((p.on_pin u).trans v),e]
    exact (from_bands (m _ u v)).change (fun j t => .inl (by
      rw [(p.active j (s.on_part u v t)).2.2]))
  have b := mt (w.groups i).mpr h
  rw [p.off_pin h,p.outside_part s w b]
  exact (a i).change (fun j t => .inl (by
    have r : j ∉ X := fun k => b (t ▸ (w.groups j).mp k)
    rw [(p.other j r).2.2]))

end NR53.Repair.Actual.Middle.Veil
end
