import NR53.TieLabMidToll
import NR53.TieLabPieceCopy
import NR53.ShrinkSlots
import NR53.UncutResetEntries
import NR53.UncutResetFinish
import NR53.ResetValid
import NR53.SpotWorkCost
import NR53.TieLabPageFamily
import NR53.TieLabSpanRoute

/-! Prepare the identity indexing used by the sparse contact solvers. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
open Wedge.Spin Phys.Reader Phys.Reader.Collect.ByOwner Branched
open Ordinary Phase NR53.Repair.Actual.Forest

section
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ}
  {A : Mat F r p} {J V : Selection p} {S : Selection r}
  {w : Fin p → ℤ} {L : Prices r h} {d : ℕ} {v : Addr} {l : Answer}
  {τ : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F} {b : Bool}
  {H : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i j : Fin n}
local notation "rc" => (Sum.inl : Fin p → Name p S)
open Postorder Postorder.Split Branched.Refill Branched.Rescan.Renew
open Phys.Reader.Collect.Balance
variable {old newer : Mem Bool} {cap : ℕ} {s : Raise.Batch F} {z' : Cabinet F}
  {C₀ : Matrix (Fin n) (Fin n) F}
open Contacts.Remap
variable {cuts : Postorder.Split.Table} {pos : Mem ℕ} {out : Raise.Done F}
  {ν : Reprice.Task (Ordinary.Name p S) n}

def clip (n d : ℕ) (x : Tableau F) (κ : Replace.Packet F) : Branched.Shrink F :=
  let y := tab 0 n id
  (((n,d),y,y),x,κ)

def walls (n d : ℕ) (out : Raise.Done F) :=
  Runs.finalGrid (Runs.fold (clip n d out.1 out.2.1).order out.2.2.1)

def folio (n d : ℕ) (labels : Mem ℕ) (out : Raise.Done F) :=
  let y := clip n d out.1 out.2.1
  page n d labels out.1.2 y.archive (Runs.build y.order out.2.2.1)

theorem all_axes (b : d ≤ n) :
    Assign (clip n d x κ).1 (Function.Embedding.refl (Fin n)) (rowBits n d) :=
  ⟨rfl,b,fun i => tab_in _ _ i.isLt,fun i => tab_in _ _ i.isLt,
    fun _ => decide_eq_true_iff.symm⟩

theorem Post.copied [NeZero n] (a : Post τ g x κ β P B K H) (b : d ≤ n) :
    Copies n κ 0 (clip n d x κ).archive 0 β.nodes := by
  have y := (all_axes (x:=x) (κ:=κ) b).slots
  obtain ⟨_,k⟩ := a.kept
  intro l v
  rw [zero_add]
  have h : l < (orderTag n κ).count := v.trans_eq a.size.symm
  obtain ⟨j,_,e,_⟩ := k.taped.colors (Nat.zero_le l) (by rw [zero_add];exact v)
  refine ⟨h,y.zone _ h,y.time _ h,y.price _ h,?_,funext (y.row _ h)⟩
  exact Eq.trans (y.pin _ h j e) e.symm

theorem reserved (a : Splice.Sound n out.2) :
    Restart.Reserved (clip n d out.1 out.2.1) := by
  intro i h
  change i < n at h
  change tab 0 n id i < out.2.1.2.1.1 ∧ tab 0 n id (tab 0 n id i) = i
  rw [a.width,tab_in _ _ h,id_eq,tab_in _ _ h]
  exact ⟨h,rfl⟩

/-! The identity crop is a valid folded input, with the original constant-pin directory. -/
structure Tiled (n d : ℕ) (out : Raise.Done F) (β : Spin.Structure (Fin n)) (P : Fin n → ℤ)
    (B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) : Prop where
  rows : d ≤ n
  sound : Splice.Sound n out.2
  board : Flip.Encodes (clip n d out.1 out.2.1).table.1 (readable n out.1) (rowBits n d)
  size : out.2.1.1 = β.nodes
  kept : ∃ U, Kept (orderTag n (clip n d out.1 out.2.1).archive).Known true 0
    β (leafValues n out.1) P (tones n d) U B

theorem Post.tiled [NeZero n] (a : Post τ g out.1 out.2.1 β P B K H)
    (r₀ : d ≤ n) (b : Splice.Sound n out.2)
    (h : Flip.Encodes out.1.1 (readable n out.1) (rowBits n d)) :
    Tiled n d out β P B := by
  have z := all_axes (x:=out.1) (κ:=out.2.1) r₀
  obtain ⟨_,k⟩ := a.kept
  have q : shades n out.1 = tones n d := congrArg Branched.signs (funext h.color)
  rw [q] at k
  exact ⟨r₀,b,z.board h,a.size,_,Copies.keep k (a.copied r₀)⟩

theorem Tiled.valid (e : Tiled n d out β P B) :
    Runs.Valid (clip n d out.1 out.2.1).order out.2.2.1 := by
  let X := clip n d out.1 out.2.1
  obtain ⟨_,k⟩ := e.kept
  have t := k.taped
  have v : Restart.Divided X out.2.2.1 := e.sound.blocks
  have r : X.count = β.nodes := e.size
  refine ⟨v.reindex,?_,?_,?_,e.rows,?_,?_⟩
  · apply Postorder.sound (e:=Equiv.refl _) (L:=β.zone)
    have b := t.span
    rw [zero_add,← r] at b
    exact b
  · intro i b
    exact tab_in 0 id b
  · intro i b
    exact tab_in 0 id b
  · intro i b a
    change i < X.rows
    change tab false X.width (fun i => decide (i < X.rows)) i = true at a
    rw [tab_in _ _ (show i < X.width from b),decide_eq_true_eq] at a
    exact a
  intro o b
  obtain ⟨j,_,f,hj,_⟩ := t.colors (Nat.zero_le o) (by rw [zero_add,← r];exact b)
  change X.order.pin o = j.val at f
  change rectangle X.count n X.archive.2.2 o j.val = 1 at hj
  rw [rectangle_in _ (show o < X.count from b) j.isLt] at hj
  change X.archive.2.2 o (X.order.pin o) = 1
  rwa [f]

theorem Tiled.short (e : Tiled n d out β P B) :
    Runs.Short.Sound (clip n d out.1 out.2.1) out.2.2.1 out.2.2.2 :=
  ⟨e.valid,reserved e.sound,e.sound.tracks⟩

/-! Recover both the contact blocks for the piles and the full rectangular output of the very same postorder. -/
theorem Tiled.orders (e : Tiled n d out β P B) (u : Post τ g out.1 out.2.1 β P B K H)
    (labels : Mem ℕ) : ∃ Y, Orders (folio n d labels out) true 0 β
      (leafValues n out.1) P (tones n d) Y B := by
  let X := clip n d out.1 out.2.1
  obtain ⟨Y,k⟩ := e.kept
  have v := (Ordered.read (Y:=X.table) e.board k e.size u.blank u.form).1
  refine ⟨Y,v.map ?_⟩
  intro l V A _ _ h i a r j b
  have q := e.valid.correct (i:=i.val) (j:=j.val) r j.isLt l
  exact q.trans (h i a r j b)

theorem Tiled.rectangle [NeZero n] (e : Tiled n d out β P B)
    (u : Post τ g out.1 out.2.1 β P B K H) : Reads d (walls n d out) K := by
  let X := clip n d out.1 out.2.1
  obtain ⟨Y,k⟩ := e.kept
  have c := Retie.pulled k.taped (forestForm H B)
  have s : X.archive.1 = β.nodes := e.size
  rw [zero_add,← s,Actual.Old.final_basis k.taped s] at c
  have y : physical ((orderTag n X.archive).motion (forestForm H B) X.archive.1) = K := by
    apply Retie.chart_unique (mat_bij k.taped.built.operator (vac_ne k.taped.built.confined.one)).1
    refine c.trans (Eq.trans ?_ (u.form.trans u.chart))
    change Uncut.change (physical (forestForm H B)) LinearMap.id = _
    ext i j
    simp [Uncut.change,axis]
  intro i j b
  have h := e.board
  rw [← u.form] at h
  exact (Runs.folded_final e.valid (i:=i.val) (j:=j.val) b j.isLt).trans
    ((Ordered.unmasked (Y:=X.table) h k s i j b).trans (congrFun (congrFun y i) j))

end

/-! The actual folded contact blocks refill every physical pile of the oriented postorder. -/
section
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ}
  {A : Mat F r p} {J V : Selection p} {S : Selection r}
  {w : Fin p → ℤ} {L : Prices r h} {d : ℕ} {v : Addr} {l : Answer}
  {τ : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {H : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i j : Fin n}
local notation "rc" => (Sum.inl : Fin p → Name p S)
open Postorder Postorder.Split Branched.Refill Branched.Rescan.Renew
open Phys.Reader.Collect.Balance
variable {old newer : Mem Bool} {cap : ℕ} {s : Raise.Batch F} {z' : Cabinet F}
  {C₀ : Matrix (Fin n) (Fin n) F}
open Contacts.Remap
variable {cuts : Postorder.Split.Table} {pos : Mem ℕ} {out : Raise.Done F}
  {ν : Reprice.Task (Ordinary.Name p S) n}
variable {file : Refill.File F} {pin : Fin n → Fin n}
  {G₀ : Fin n → FamilyOut F (Fin n)} {R : ℕ} {Z : Grid F}

section

structure Folio (file : Refill.File F) (τ : Reprice.Task (Ordinary.Name p S) n)
    (β : Spin.Structure (Fin n)) (π P : Fin n → ℤ)
    (B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) (K : Matrix (Fin n) (Fin n) F)
    (pin : Fin n → Fin n) (G₀ : Fin n → FamilyOut F (Fin n)) : Prop where
  size : file.width = n
  all : β.zone = Set.univ
  parts : ∃ γ Y, Equivalent β γ ∧ Tops file (Uncut.change K (mat B)) (Recording.label τ)
    π P file.count γ B Y pin G₀

set_option maxHeartbeats 800000 in
theorem Tiled.realized (e : Tiled n d out β P B) (a : Post τ g out.1 out.2.1 β P B K H)
    (v : Recording.label ν = Recording.label τ)
    (c : Tolls ν (leafValues n out.1)) (l : ∀ i, labels i.val = (Recording.label τ i).val) :
    ∃ pin G₀, Folio (folio n d labels out) ν β (leafValues n out.1) P B K pin G₀ := by
  have b : respects (Recording.label ν) β := by rw [v];exact a.pairs
  have lab : ∀ i, (folio n d labels out).root i.val = (Recording.label ν i).val :=
    fun i => (l i).trans (congrArg Fin.val (congrFun v.symm i))
  obtain ⟨Y,k⟩ := e.orders a labels
  obtain ⟨γ,T',w,t,q,_⟩ := k.orient (Actual.paired k.kept.taped.built b) (Branched.sign_odd _)
  obtain ⟨pin,G₀,u⟩ := Refill.complete q (Reader.binary ν) lab (Actual.named t)
    (fee_parity t c) (fun _ _ => rfl) (fun _ _ => rfl) (a.size.trans w.nodes.symm)
    (w.blank a.blank)
  rw [a.form,a.chart] at u
  exact ⟨pin,G₀,rfl,a.all,γ,T',w,u⟩

namespace Folio
variable (b : Folio file τ β π P B K pin G₀)
include b

theorem fixed (i : Fin n) : pin (pin i) = pin i := by
  obtain ⟨γ,_,e,k⟩ := b.parts
  exact (k.split.inside _ (by rw [e.zone,b.all];trivial : i ∈ γ.zone)).2

theorem same (i j : Fin n) : pin i = pin j ↔ β.together i j := by
  obtain ⟨γ,_,e,k⟩ := b.parts
  have a (i : Fin n) : i ∈ γ.zone := by rw [e.zone,b.all];trivial
  exact (k.split.same i (a i) j (a j)).trans (e.same _ _)

theorem at_pin {k : Fin n} (m : pin k = k) :
    Refill.Branch file (Uncut.change K (mat B)) (Recording.label τ) π P file.count B k
      (Reader.part pin k) (G₀ k) := by
  obtain ⟨γ,_,e,f⟩ := b.parts
  exact f.part _ ⟨by rw [e.zone,b.all];trivial,m⟩

end Folio

end

/-! The exposed outputs of the refill agree with the mathematical pin, price and pile on every axis. -/
section

def deck (file : Refill.File F) (R : ℕ) (Z : Grid F) : Cabinet F :=
  ((((Restart.board file (fun _ => 0),file.fees),0,0,fun _ => 0),R,Z),file.towers)

theorem deck_shade (n : ℕ) (file : Refill.File F) (R : ℕ) (Z : Grid F) :
    shade n (deck file R Z) = rowBits n file.rows := Restart.side_eq _ _

namespace Folio
variable (b : Folio file τ β π P B K pin G₀)
include b

theorem past (i : Fin n) : TrueDepth (file.pile n file.count i) ∧
    π i = originalPrice i (pin i) (P i) (file.pile n file.count i) :=
  (b.at_pin (b.fixed i)).past i rfl

theorem line (i : Fin n) : file.line i.val = file.cell i.val file.count :=
  tab_in _ _ (i.isLt.trans_eq b.size.symm)

theorem head (i : Fin n) : file.heads i.val = (pin i).val := by
  rw [Refill.File.heads,tab_in _ _ (i.isLt.trans_eq b.size.symm),b.line]
  exact ((b.at_pin (b.fixed i)).live i rfl).head

theorem fee : evalAt n file.fees = P := by
  funext i
  change file.fees i.val = _
  rw [Refill.File.fees,tab_in _ _ (i.isLt.trans_eq b.size.symm),b.line]
  exact ((b.at_pin (b.fixed i)).live i rfl).price

theorem tower : piles n (deck file R Z) = file.pile n file.count := by
  funext i
  change file.towers i.val = _
  rw [Refill.File.towers,tab_in _ _ (i.isLt.trans_eq b.size.symm),b.line]
  rfl

theorem current : currentPin n (deck file R Z) = pin := by
  funext i
  have v : (deck file R Z).1.1.1.1.2.1 i.val < n :=
    (b.head i).trans_lt (pin i).isLt
  rw [currentPin,dite_eq_left v]
  exact Fin.ext (b.head i)

theorem correct : Proper n (deck file R Z) := by
  intro i
  rw [b.current]
  exact b.head i

theorem leaf : leafPrice n (deck file R Z) = π := by
  rw [leafPrice,b.current,b.tower]
  change startPrices (file.pile n file.count) pin (evalAt n file.fees) = _
  rw [b.fee]
  exact funext (fun i => (b.past i).2.symm)

end Folio

end

/-! The physical pile family is a legitimate input to the next level of the ascent. -/
section
open Restart
namespace Folio
variable (b : Folio file τ β π P B K pin G₀)

include b

def hubs (b : Folio file τ β π P B K pin G₀) :
    Hubs (localFamily (silent F n) pin 0) (Main pin) where
  ofAxis i := ⟨pin i,b.fixed _⟩
  hub := Subtype.val
  tip := Subtype.val
  own i := Subtype.ext i.property
  diff i := Ne.symm i.property
  cover i := by
    by_cases c : pin i = i
    · exact .inl c.symm
    exact .inr ⟨⟨i,c⟩,rfl⟩
  exists_tip i := by
    obtain ⟨k,e,h⟩ := (b.at_pin i.property).shelf.other
    exact ⟨⟨k,fun a => h (a.symm.trans e)⟩,Subtype.ext e⟩
  direction _ := rfl

theorem hub_part (k : Main pin) : {i | b.hubs.ofAxis i = k} = Reader.part pin k.val := by
  ext i
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem loaded :
    Loaded b.hubs (tones n file.rows) P (file.pile n file.count) (outputs pin G₀) := by
  intro k
  rw [b.hub_part k]
  exact (b.at_pin k.property).shelf

theorem panel (a : Alt K) (j : Function.Injective (mat B)) :
    Panel b.hubs (Recording.label τ) (Front.paint n (deck file R Z).1.1)
      (evalAt n file.fees) (piles n (deck file R Z)) K (mat B) := by
  rw [b.fee,b.tower]
  change Panel _ _ (Branched.signs (shade n (deck file R Z))) _ _ _ _
  rw [deck_shade]
  refine ⟨a,j,fun _ t => (b.at_pin t).tree,⟨_,b.loaded⟩,
    fun i => (b.past i).1,?_⟩
  intro i
  apply Fin.ext
  change (P (pin i) % 2).toNat = (P i % 2).toNat
  rw [(b.at_pin (b.fixed i)).tint i rfl]

theorem listed (a : Alt K) (j : Function.Injective (mat B)) (v : Contained g β) :
    Listed g (Recording.label τ) (deck file R Z) K (mat B) :=
  ⟨_,_,inferInstanceAs (Fintype (Tips pin)),inferInstanceAs (Fintype (Main pin)),_,b.hubs,
    b.panel a j,b.current,fun i k t => v i k
      ((b.same _ _).mp (congrArg Subtype.val t))⟩

end Folio
end

/-! The physical cut has the certified singleton prices and span, with the full rectangle and all current inequalities. -/
def discharge (n d : ℕ) (labels : Mem ℕ) (out : Raise.Done F) (R : ℕ) (Z : Grid F) : Atlas F :=
  (deck (folio n d labels out) R Z,walls n d out)

theorem discharge_count (i : Fin n) :
    Repair.length (piles n (discharge n d labels out R Z).1 i) = spanAt out.2.1 i.val := by
  let f := folio n d labels out
  let a := clip n d out.1 out.2.1
  have h : i.val < f.width := i.isLt
  have w : i.val < a.width := i.isLt
  refine (Restart.BySpan.tower_spanAt (f,default,fun _ => 0) h).trans ?_
  change spanAt a.archive i.val = _
  rw [Restart.BySpan.renamed_spanAt a w]
  change spanAt out.2.1 (tab 0 n id i.val) = _
  rw [tab_in _ _ i.isLt,id_eq]

theorem discharge_shade (n d : ℕ) (labels : Mem ℕ) (out : Raise.Done F) (R : ℕ) (Z : Grid F) :
    shade n (discharge n d labels out R Z).1 = rowBits n d := Restart.side_eq _ _

theorem posted_direct (h : Holds A w L J S a d v l x) (q : readColors n x = rowBits n d) :
    Flip.Encodes x.1 (readable n x) (rowBits n d) := by
  obtain ⟨_,_,_,u,_⟩ := h.form
  rw [same_board u,← q,show readColors n x = _ from funext u.color]
  exact u

theorem Tiled.level [NeZero n] (e : Tiled n d out β P B)
    (a : Post τ g out.1 out.2.1 β P B K H)
    (v : Recording.label ν = Recording.label τ)
    (c : Tolls ν (leafValues n out.1)) (l : ∀ i, labels i.val = (Recording.label τ i).val)
    (b : Alt K) (s : Graded K (rowBits n d) Bool.not) (R : ℕ) (Z : Grid F) :
    let z := discharge n d labels out R Z
    Levelled ν g z.1 z.2 K (mat B) ∧ leafPrice n z.1 = leafValues n out.1 ∧
      evalAt n z.1.1.1.1.2 = P := by
  obtain ⟨pin,G₀,p⟩ := e.realized a v c l
  obtain ⟨_,k⟩ := e.kept
  have j := (mat_bij k.taped.built.operator (vac_ne k.taped.built.confined.one)).1
  refine ⟨⟨⟨b,?_,e.rectangle a⟩,p.correct,p.listed b j a.sub,?_,?_⟩,p.leaf,p.fee⟩
  · rw [discharge_shade];exact s
  · change SoundAt g (evalAt n (folio n d labels out).fees)
      (currentPin n (deck (folio n d labels out) R Z)) K
    rw [p.fee,p.current]
    exact fun i j h m => a.legal _ _ h (mt (p.same i j).mpr m)
  · change Tolls ν (leafPrice n (deck (folio n d labels out) R Z))
    rwa [p.leaf]

end

end NR53.Repair.Actual.Middle
