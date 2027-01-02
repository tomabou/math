import NR15.Root.MdTilt
import NR15.Root.MdBefore
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR15.Root.Tilt
open NR15.Root.Pivot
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


open NR53.Branched.Rounds
def idleFee (δ : ℝ) (N H M : ℕ) : ℝ :=
  max ((N:ℝ) + (↑(H*H):ℝ)*Slice.rate N) (choice δ N H M (size H M 0))

def Enabled (a : Primer F) (N H b M : ℕ) :=
  ∃ x : Wave F, operate a = x.operand ∧ a.1.1.1 = x.width ∧
    x.width ≤ N ∧ x.old.1 ≤ N ∧ a.2.1.1 + 1 ≤ H*H ∧
    Prepared x (supplyAt x a.2.1 a.2.2) (a.2.1.1+1) [] N H M (size H M 0)
      (widthBound b M)

theorem paid_report {X₀ : ι → Primer F} {b₁ : ι → ℕ} (e : 0 < δ)
    (v : ∀ i, Enabled (X₀ i) (N i) (H i) (b₁ i) (M₀ i)) :
    Paid F (fun i => (X₀ i,H i,M₀ i)) (fun i => report (X₀ i))
      (fun i => idleFee δ (N i) (H i) (M₀ i)) := by
  unfold Enabled at v
  choose X laws using v
  let T := fun i => idleFee δ (N i) (H i) (M₀ i)
  have a := fun i => (laws i).2.2.2.2.2
  have d := fun i => (a i).eligible
  have ge : Budget T := fun i => le_max_of_le_right
    (le_max_of_le_left ((a i).given e).one)
  let arg := fun i => (X₀ i,H i,M₀ i)
  have u := Paid.input (a:=arg) (T:=T) (F:=F)
  have view := u.fst
  have q : Fixed F (fun u : Primer F => operate u) := by circuit
  have z : Paid F arg (fun i => (X i).operand) T :=
    (view.seq (q.paid _ ge)).congr (fun i => (laws i).1)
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
  have cost := choice_paid e a
  exact (((th.pair cols).pair u.snd).seq (cost.mono (fun i => le_max_right _ _))).congr
    fun i => congrArg shortOutput (laws i).1.symm


end NR15.Root.Tilt

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR15.Root.Tilt
open NR15.Root.Solo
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


variable (v : First n N H a b₀ M₀ c ρ s z.old D p₀ z.board.2.1)
  (u : Shelf.Ok z c r ρ π τ s Q A₀ A)
include u v

open NR53.Repair.Actual.Middle
theorem ready_count :
    (idle z).height ≤ 3 * Fintype.card {i // s i = true} := by
  have t := u.width
  subst n
  have d := u.wave (v:=fun _ => false) (ω:=fun _ => false) (Δ:=∅) (W:=[])
    (fun _ => by simp) (fun _ => by simp) (by simp) (by simp) (Set.empty_subset _)
  have g := d.tape.clean.build
  have h₀ := g.good.sound.empty
  have y : (0:ℤ) + weight τ [] = 0 := by simp [weight]
  have h : vac (A.C (term F (([] : List (Fin z.width)).reverse) * 1)) ≠ 0 := by
    rw [List.reverse_nil,show term F ([] : List (Fin z.width)) = 1 from rfl,one_mul,Form.one,map_one]
    exact one_ne_zero
  have ch : Chose ∅ c.zone A₀ 1 := ⟨[],by simp,fun i => by simp,g.confined.one.symm⟩
  obtain ⟨_,_,_,_,h⟩ := Wave.capacity d h₀ y h ch
  exact h

theorem status :
    Prepared (idle z) (supplyAt (idle z) D p₀) (D.1+1) [] N H M₀ (size H M₀ 0) (widthBound b₀ M₀) ∧
    operate (pv) = (idle z).operand := by
  have t := u.width
  subst n
  have d := u.wave (v:=fun _ => false) (ω:=fun _ => false) (Δ:=∅) (W:=[])
    (fun _ => by simp) (fun _ => by simp) (by simp) (by simp) (Set.empty_subset _)
  have k := (v.inflated.boundary d).1
  have dep := v.room.hinge
  have cnt := v.rows
  have span := v.room.room
  have h := ready_count v u
  have r := v.run
  have s := Nat.le_mul_of_pos_right H v.room.active
  refine ⟨⟨⟨v.room.room,by omega,by omega,v.count,?_⟩,
    k,by unfold Pivot.size; rw [mul_assoc,Nat.zero_div];omega,
    fun l => ((v.regular l).boundary d).2.1⟩,?_⟩
  · exact (logFactor_mono (by omega : D.1+1 ≤ N)).trans (by omega)
  exact congrArg (fun j => (z.board.2.1,j)) (starter_wave v.inflated u).2.symm

theorem height :
    (Prod.fst (Prod.snd (rv))).1+1 ≤ H*H - Fintype.card {i // s i = true} := by
  obtain ⟨p,t⟩ := status v u
  have y := p.eligible.records (j:=2*(idle z).height) le_rfl
  have h := ready_count v u
  have g := v.rows
  have b : report (pv) = shortOutput (idle z).operand := congrArg shortOutput t
  rw [b]
  change (idle z).notes.1 + 1 ≤ _
  omega

theorem wait_idle (g : Weave.Rated n z.old c.zone π) :
    Pack n N H a b₀ M₀ c ρ π s z.old (Prod.fst (Prod.snd (rv)))
      (Prod.snd (Prod.snd (rv))) z.board.2.1 := by

  exact lower v.room (Solo.wait_idle v.inflated u g) v.count v.rows (height v u)

theorem activate (pre : Fresh n z.old c π)
    (l : Match.Lined s (lowTable z.old z.board.2.1 N H a (Spin.physical (forestForm A A₀))) V) :
    ∃ q Q' G C,
      StoredRoll n N H a b₀ M₀ (refreshed z) V (Prod.fst (Prod.snd (rv))) (Prod.snd (Prod.snd (rv)))
        c r ρ π q s Q' G C ∧
      (∀ i ∉ c.zone, q i = τ i) ∧
      forestForm C G = forestForm A A₀ ∧
      Weave.Shadow s z.old s (refreshed z).old ∧
      Pivot.Same n z.old (refreshed z).old (fun i => i ∈ c.hidden) z.board.2.1 z.board.2.1 := by

  have b := lt_of_lt_of_le (by decide : 0 < 2) v.room.big
  obtain ⟨q,Q',G,C,w,x,g,sh,e⟩ := Solo.activate v.inflated u pre (by rw [low_raised b];exact l)
  have y : (refreshed z).old.1 ≤ N := sh.1.symm.trans_le v.count
  have br := lower v.room w.tray y v.rows (height v u)
  refine ⟨q,Q',G,C,⟨w.ok,br,?_⟩,x,g,sh,e⟩
  have t := w.lined
  rw [low_raised b] at t
  exact t



omit u v in
theorem enabled (q : First n N H a b₀ M₀ c ρ s z.old D p₀ z.board.2.1)
    (p : Shelf.Ok z c r ρ π τ s Q A₀ A) :
    Enabled (primer z D p₀) N H b₀ M₀ := by
  obtain ⟨g,r⟩ := status q p
  exact ⟨idle z,r,rfl,p.width.trans_le ((Nat.le_add_right _ _).trans q.room.cols)
    ,q.count,q.run.trans (Nat.sub_le ..),g⟩
end NR15.Root.Tilt
