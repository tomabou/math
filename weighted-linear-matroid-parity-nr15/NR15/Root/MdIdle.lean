import NR15.Root.MdRepoll
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR15.Root.Pivot
open NR53 NR53.Branched.UpperFile
open NR53.Front (Pile)
open NR53.Wedge Spin Spin.Deferred Wedge.Recover

open NR53.Phys NR53.Phys.Reader.Collect.Balance NR53.Branched.Rescan.Period
open NR15.Flag Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {n h s t m j d D i l k : ℕ} {T : ι → ℝ}
  {x : Wave F} {M : Mem (Pile F)} {Z : List (Fin x.width)}
  {sides₀ : Fin x.width → Bool} {root ρ : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π τ : Fin x.width → ℤ}
  {Q : FamilyOut F (Fin x.width)} {Δ : Set (Fin x.width)} {W : List (Fin x.width)}
  {A : Form F (Fin x.width → F)}
  {A₀ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {y : Ext F (Fin x.width → F)} {w b : ℤ}
variable {N H S L P : ι → ℕ} {X : ι → Wave F} {B : ι → Mem (Pile F)} {G : ι → NR53.Job F}

open NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Postorder.Split.Pages.Compressed
open NR53.Branched NR15.Flag.Panel


open NR15.Root.Mid NR15.Root.Slice NR15.Root.Tidy NR15.Root.Needles
variable {a N₁ H₁ M₁ Q₁ : ℕ} {f : Postorder.Split.Table} {p : Mem ℕ}
  {V U W₀ : Grid F} {g : Mem Bool}
  {F₁ : ι → Postorder.Split.Table} {p₁ : ι → Mem ℕ} {Q₀ Q₁₀ M₀ a₀ : ι → ℕ}
  {V₁ U₁ W₁ : ι → Grid F} {Y : ∀ i, List (Fin (X i).width)}

open NR53.Repair.Actual.Middle.Veil.Release
open NR15.Root.Weave NR15.Cedar NR15.Root.Labels
variable {q b : ℕ} {z : Shelf F}

abbrev Primer (F : Type) := ((ℕ × Replace.Packet F) × Mem Bool × Mem ℤ) × Postorder.Split.Table × Mem ℕ

def starter (n : ℕ) (κ : Replace.Packet F) (bits : Mem Bool) (fees : Mem ℤ)
    (D : Postorder.Split.Table) (p₀ : Mem ℕ) : Primer F :=
  (((n,κ),bits,fees),D,p₀)

def primer (z : Shelf F) (D : Postorder.Split.Table) (p₀ : Mem ℕ) : Primer F :=
  starter z.width z.old z.board.2.1 z.fee D p₀

def operate (a : Primer F) : Operand F :=
  (a.1.2.1,renew a.1.1.1 a.1.1.2 a.1.2.2)

def report (a : Primer F) :=
  shortOutput (operate a)

def refreshed (z : Shelf F) : Shelf F :=
  ((z.1.1,(renew z.width z.old z.fee).refreshed),z.owner,z.cut)

def tableAt (a : Primer F) : Needles.Stock F :=
  ((a.1.1.1,(operate a).2.1),a.2)

def idleFee (δ : ℝ) (N H M : ℕ) : ℝ :=
  max ((N:ℝ) + (↑(H*H):ℝ)*Slice.rate N) (Press.bill δ H (size H M 0) N)

def Enabled (a : Primer F) (N H b M : ℕ) :=
  ∃ x : Wave F, operate a = x.operand ∧ a.1.1.1 = x.width ∧
    x.width ≤ N ∧ x.old.1 ≤ N ∧ a.2.1.1 + 1 ≤ H*H ∧
    Conditions x (supplyAt x a.2.1 a.2.2) (a.2.1.1+1) [] N H (size H M 0)
      (widthBound b M)

theorem paid_report {X₀ : ι → Primer F} {b₁ : ι → ℕ} (e : 0 < δ)
    (v : ∀ i, Enabled (X₀ i) (N i) (H i) (b₁ i) (M₀ i)) :
    Paid F X₀ (fun i => report (X₀ i))
      (fun i => idleFee δ (N i) (H i) (M₀ i)) := by
  unfold Enabled at v
  choose X laws using v
  let T := fun i => idleFee δ (N i) (H i) (M₀ i)
  have a := fun i => (laws i).2.2.2.2.2
  have d := fun i => (a i).eligible
  have ge : Budget T := fun i => le_max_of_le_right
    (Press.Room.one ⟨(a i).lists.pos,(a i).lists.outer,
      (a i).width.trans_le (laws i).2.2.1,e⟩)
  have view := Paid.input (a:=X₀) (T:=T) (F:=F)
  have q : Fixed F (fun u : Primer F => operate u) := by circuit
  have z : Paid F X₀ (fun i => (X i).operand) T :=
    (q.paid _ ge).congr (fun i => (laws i).1)
  have th := z.thenFixed (show Fixed F (fun a : Operand F => thin a) by circuit) ge
  have time (i) : demand (stock (X i) (X₀ i).2.1 (X₀ i).2.2) ≤ T i := by
    apply le_max_of_le_left
    have m := (laws i).2.2.1
    change ((X i).old.1:ℝ)+(((X₀ i).2.1.1:ℝ)+1)*
      ((((X i).width:ℝ)+1)*logFactor (X i).old.1) ≤ _
    have bound : (X₀ i).2.1.1+1 ≤ H i*H i := (laws i).2.2.2.2.1
    have s : (X i).old.1 ≤ N i := (laws i).2.2.2.1
    have j : (((X₀ i).2.1.1:ℝ)+1) ≤ (↑(H i*H i):ℝ) := by exact_mod_cast bound
    apply add_le_add (Nat.cast_le.mpr s)
    exact mul_le_mul j (mul_le_mul (add_le_add_left (Nat.cast_le.mpr (by omega : (X i).width ≤ N i)) 1)
      (Nat.cast_le.mpr (logFactor_mono s)) (by positivity) (zero_le_one.trans (Spur.one_base _)))
      (by positivity) (by positivity)
  have w := (view.fst.fst.fst.congr (fun i => (laws i).2.1)).pair z.snd.fst
  have cols := (w.pair view.snd).seq (Needles.paid_stock _ time)
  have cost := Canvas.fast_paid e (fun i => size (H i) (M₀ i) 0) (fun i => (X i).operand)
    (fun _ => []) (fun i => (d i).valid) _ _ (fun i => (d i).uses)
    (fun i => (d i).bounded) (fun i => (a i).given) (fun i => (a i).lists)
  exact ((th.pair cols).seq (cost.mono (fun i => le_max_right _ _))).congr
    fun i => congrArg shortOutput (laws i).1.symm

def idle (z : Shelf F) : Wave F := z.launch (fun _ => false) (fun _ => false)

theorem empty_job (h : (Flip.build x.flipArg).2.1.1 = 0) (w : x.live = fun _ => false) :
    x.job = renew x.width x.old x.fee := by
  unfold Wave.job renew gather
  rw [h,w]
  rfl



end NR15.Root.Pivot
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Solo
open NR15.Root.Pivot
open NR15.Root.Mid
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Front (Pile)
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Phys NR53.Phys.Reader.Collect.Balance NR53.Branched.Rescan.Period
open NR15.Flag Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ₀ : ℝ}
  {n h t m j d d₀ i l k : ℕ} {T : ι → ℝ} {N H a b₀ M₀ Q₀ e₀ : ℕ} [NeZero n]
  {s : Fin n → Bool} {r ρ φ : Fin n → Fin n}
  {c : Upper (Fin n)} {π τ χ : Fin n → ℤ}
  {Q : FamilyOut F (Fin n)} {Δ : Set (Fin n)} {W Z : List (Fin n)}
  {A K : Form F (Fin n → F)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {y : Ext F (Fin n → F)} {w b : ℤ} {V : Grid F}

open NR15.Tier.Track NR15.Root.Weave NR53.Branched.Restitch
open NR53.Branched.Reduce NR53.Branched.Reduce.Peel
open NR53.Postorder

variable {z : Shelf F} {ω : Mem Bool}


open NR15.Root.Slice NR15.Root.Mid NR15.Root.Weave NR15.Root.Needles
open NR53.Postorder.Split NR53.Repair.Actual NR53.Wedge.Spin.Deferred.Nested.Cut
variable {D : Postorder.Split.Table} {p₀ : Mem ℕ} {G : Grid F} {Y : List (Fin n)}
  {r₁ : Fin n → Fin n} {Q₁ : FamilyOut F (Fin n)}
  {A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {C B : Form F (Fin n → F)} {q : Fin n → ℤ}

open NR53.Recovery NR53.Recovery.Book.Double NR53.Recovery.Mid.Fir NR53.Recovery.Mid.Fir.Fast
open NR53.Recovery.Mid.Fir.Fast.Segments NR53.Contacts NR53.Phys.Reader.Collect.Balance
open NR53.Postorder.Split.Pages.Compressed
variable {pin : Fin n → Fin n} {R : ℕ} {ξ : Mem ℕ} {live : Mem Bool}

open NR53.Phys.Recording
open scoped symmDiff
variable {p m₀ : ℕ} {S₀ S S' : Selection m₀} {J : Selection p}
  {sub : S ⊆ S₀} {a₀ : Branched.Layout p S n}
  {t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {dist : Prices m₀ h} {A' : Mat F m₀ p} {w₀ : Fin p → ℤ}
  {δ : ℤ} {η : Fin n → ℤ}
  {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {i₀ : Fin n}

open NR53.Wedge.Spin.Deferred.Ledger Skew
variable {I : Type} [Fintype I] [DecidableEq I] 
  {u₀ : Parent F I n k (mates (layout t₀))} {D₀ : I → Act F n}
  {log : Binder F} {j₀ : ℕ} {keep : Mem Bool} {answer : Packing.Choice}

open NR15.Cedar NR15.Root.Labels NR53.Repair.Actual.Middle.Veil.Release
local notation "pv" => primer z D p₀
local notation "rv" => report (pv)

variable (v : Starter n N H a b₀ M₀ c ρ s z.old D p₀ z.board.2.1)
  (u : Shelf.Ok z c r ρ π τ s Q A₀ A)
include u v

theorem starter_wave :
    Enabled (pv) N H b₀ M₀ ∧
    (idle z).job = renew z.width z.old z.fee := by
  have t := u.width
  subst n
  have b := u.wave (v:=fun _ => false) (ω:=fun _ => false) (Δ:=∅) (W:=[])
    (fun _ => by simp) (fun _ => by simp) (by simp) (by simp) (Set.empty_subset _)
  obtain ⟨_,k,_⟩ := v.boundary b
  have e : (Flip.build (idle z).flipArg).2.1.1 = 0 :=
    b.pivots (Z:=[]) (fun i => by simp) (by simp)
  have h := empty_job (x:=idle z) e rfl
  refine ⟨⟨idle z,?_,rfl,(Nat.le_add_right _ _).trans v.room.cols,v.count,?_,k⟩,h⟩
  · exact congrArg (fun q => (z.board.2.1,q)) h.symm
  exact v.run.trans (Nat.sub_le ..)

theorem wait_idle (g : Weave.Rated n z.old c.zone π) :
    Tray n N H a b₀ M₀ c ρ π s z.old (Prod.fst (Prod.snd (rv)))
      (Prod.snd (Prod.snd (rv))) z.board.2.1 := by
  have h := (starter_wave v u).2
  have t := u.width
  subst n
  have b := u.wave (v:=fun _ => false) (ω:=fun _ => false) (Δ:=∅) (W:=[])
    (fun _ => by simp) (fun _ => by simp) (by simp) (by simp) (Set.empty_subset _)
  change Tray _ _ _ _ _ _ _ _ _ _ _ (shortOutput (z.board.2.1,renew z.width z.old z.fee)).2.1
    (shortOutput (z.board.2.1,renew z.width z.old z.fee)).2.2 _
  rw [← h]
  exact v.silent b g

def Fresh (n : ℕ) (κ : Replace.Packet F) (c : Upper (Fin n)) (π : Fin n → ℤ) :=
  ∀ y : Refill.File F, y.tape = κ → (∀ i ∈ c.zone, y.table.2 i.val = π i) →
    Initial y n (clean n y c.hidden)

theorem activate (pre : Fresh n z.old c π)
    (l : Match.Lined s (lowTable z.old z.board.2.1 N H a (Spin.physical (forestForm A A₀))) V) :
    ∃ q Q' G C,
      Roll n N H a b₀ M₀ (refreshed z) V (Prod.fst (Prod.snd (rv))) (Prod.snd (Prod.snd (rv)))
        c r ρ π q s Q' G C ∧
      (∀ i ∉ c.zone, q i = τ i) ∧
      forestForm C G = forestForm A A₀ ∧
      Weave.Shadow s z.old s (refreshed z).old ∧
      Pivot.Same n z.old (refreshed z).old (fun i => i ∈ c.hidden) z.board.2.1 z.board.2.1 := by
  have h := (starter_wave v u).2
  have t := u.width
  subst n
  have d := u.wave (v:=fun _ => false) (ω:=fun _ => false) (Δ:=∅) (W:=[])
    (fun _ => by simp) (fun _ => by simp) (by simp) (by simp) (Set.empty_subset _)
  letI : NeZero (idle z).width := inferInstanceAs (NeZero z.width)
  obtain ⟨q,Q',G,C,w,k,x,g,e,sh⟩ := Starter.active (z:=idle z) (Y:=c.hidden) v d
    (pre (firstAt (idle z)) rfl (fun i _ => u.fees i)) u.scope
  have y : refreshed z = replaceTape (idle z) :=
    congrArg (fun j : Postorder.Job F => (((z.1.1,j.refreshed),z.owner,z.cut) : Shelf F)) h.symm
  have z₁ : report (pv) = shortOutput (idle z).operand :=
    congrArg shortOutput (congrArg (fun j => (z.board.2.1,j)) h.symm)
  rw [y,z₁]
  refine ⟨q,Q',G,C,⟨w,k,?_⟩,x,g,sh,e⟩
  have dep := v.leaves.deep u.lasting u.tape
  have ink : (fun i : Fin z.width => z.board.2.1 i.val) = s := funext u.values.color
  have b (t) (w : t < z.old.1) (o : ¬ Slice.heavy z.width z.old z.board.2.1 (Slice.sort N H a) t) :
      Old.area z.width z.old t ⊆ c.hiddenᶜ := by
    unfold Slice.heavy at o
    rw [ink] at o
    exact Pivot.away u.tape dep (upward _ _) v.strong.ripe (Nat.zero_le _)
      (by rw [zero_add,← u.length];exact w) o
  have g' : forestForm C G = forestForm A A₀ := g
  have e' : Pivot.Same z.width z.old (idle z).job.refreshed (fun i => i ∈ c.hidden)
      z.board.2.1 z.board.2.1 := e
  have w := minor (K:=Spin.physical (forestForm A A₀)) e' b
  change Match.Lined (Bands.colors z.width z.board.2.1)
    (lowTable (idle z).job.refreshed z.board.2.1 N H a
      (Spin.physical (forestForm C G))) V
  have x : Bands.colors z.width z.board.2.1 = s := ink
  rw [x]
  have m : (Spin.physical (forestForm C G) : Matrix (Fin z.width) (Fin z.width) F) = Spin.physical (forestForm A A₀) := congrArg Spin.physical g'
  rw [m,← w]
  exact l


end NR15.Root.Solo

