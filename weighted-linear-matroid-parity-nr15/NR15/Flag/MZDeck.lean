import NR15.Flag.MZRig
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Macro.Migrate
open NR53 NR53.Front Finset NR53.Skew NR53.Skew.Hubs NR53.Phys
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Branched NR53.Branched.Restart NR53.Branched.Refill NR53.Branched.Rescan.Period
open NR53.Packing NR53.Branched.Rescan.Period.Bound
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle NR53.Repair.Actual.Middle.Veil
open NR53.Repair.Actual.Middle.Veil.Release NR53.Repair.Actual.Middle.Veil.Prefixes
open NR15.Root NR15.Root.Mid NR15.Flag.Glass NR15.Flag.Lobby NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p n d N H M b t T : ℕ} [NeZero n]
    {S S₀ : Selection r} {s : S ⊆ S₀} {task : Reprice.Task (Ordinary.Name p S₀) n}
    {c ξ ζ : Upper (Fin n)} {f ρ : Fin n → Fin n} {π τ q : Fin n → ℤ}
    {Q P A₁ P₁ P₂ : FamilyOut F (Fin n)}
    {A₀ E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A G G₁ : Wedge.Form F (Fin n → F)}
    {z : Shelf F} {U V W : Grid F} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
    {a : Mem ℕ} {h : Mem F} {u : Addr} {x y : Cabinet F}
    {j : Fin n → Fin n} {Y : Fin n → FamilyOut F (Fin n)}

open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR15.Flag.Rail (desk Loaded thin_desk pack)
variable {ν : Fin n → Prop} {marks : Mem Bool} {lo L C : ℕ}


open NR53.Repair.Actual.Forest Matrix NR53.Contacts.Remap
open NR15.Spur NR15.Filtered NR15.Reel NR15.Height
variable {e : Fin n ≃ Fin n} {χ : Fin n → Bool}
  {κ η : Replace.Packet F} {k l : ℕ} {i : Fin n}
  {Z R : Set (Fin n)} {lit : Mem Bool} {p₁ : Mem ℕ}
variable {ι : Type*} {X : Type} {B : ι → ℝ}
section Raw
variable {n d : X → ℕ} {l w r : X → Mem ℕ}

theorem pay_grid {V : X → Grid F} (x : ι → X) (b : Budget B)
    (c : ∀ i, ((d (x i):ℝ) ≤ B i ∧ (n (x i):ℝ) ≤ B i ∧
      (d (x i):ℝ)*n (x i) ≤ B i))
    (u : Fixed F n) (v : Fixed F d) (k : Fixed F l) (t : Fixed F V) :
    Paid F x (fun i => grid (n (x i)) (d (x i)) (l (x i)) (V (x i))) B := by
  have a := Fixed.var (F:=F) (X:=(X × ℕ) × ℕ)
  have y := a.fst.fst.seq k
  exact v.payRect u (((a.fst.fst.seq t).get (y.get a.fst.snd)).get (y.get a.snd)) x b c

theorem pay_ungrid {V : X → Grid F} (x : ι → X) (b : Budget B)
    (c : ∀ i, ((d (x i):ℝ) ≤ B i ∧ (n (x i):ℝ) ≤ B i ∧
      (d (x i):ℝ)*n (x i) ≤ B i))
    (u : Fixed F n) (v : Fixed F d) (k : Fixed F l) (t : Fixed F V) :
    Paid F x (fun i => ungrid (n (x i)) (d (x i)) (l (x i)) (V (x i))) B := by
  have a := Fixed.var (F:=F) (X:=(X × ℕ) × ℕ)
  have y := a.fst.fst.seq k
  have g := v.payRect u (((a.fst.fst.seq t).get a.fst.snd).get (y.get a.snd)) x b c
  exact (((u.paid x b).pair (k.paid x b)).pair g).seq
    (Fixed.payTab (show Fixed F (fun z : (ℕ × Mem ℕ) × Grid F => z.1.1) by circuit)
      (show Fixed F (fun _ : (ℕ × Mem ℕ) × Grid F => fun _ : ℕ => (0:F)) by circuit) (show Fixed F (fun z : ((ℕ × Mem ℕ) × Grid F) × ℕ =>
        z.1.2 (z.1.1.2 z.2)) by circuit) _ b (fun i => (c i).2.1))

theorem pay_labels (x : ι → X) (b : Budget B) (c : ∀ i, (n (x i):ℝ) ≤ B i)
    (u : Fixed F n) (k : Fixed F l) (v : Fixed F w) (p : Fixed F r) :
    Paid F x (fun i => labels (n (x i)) (l (x i)) (w (x i)) (r (x i))) B := by
  have a := Fixed.var (F:=F) (X:=X × ℕ)
  exact u.payTab (.num 0)
    ((a.fst.seq v).get ((a.fst.seq p).get ((a.fst.seq k).get a.snd))) x b c

theorem pay_badge {m : X → Mem Bool} (x : ι → X) (b : Budget B)
    (c : ∀ i, (n (x i):ℝ) ≤ B i) (u : Fixed F n) (k : Fixed F l) (p : Fixed F m) :
    Paid F x (fun i => badge (n (x i)) (l (x i)) (m (x i))) B := by
  have a := Fixed.var (F:=F) (X:=X × ℕ)
  exact u.payTab (show Fixed F (fun _ : X => false) by circuit)
    ((a.fst.seq p).get ((a.fst.seq k).get a.snd)) x b c

end Raw

namespace Rig
variable (x : ι → Rig F) (N₀ H₀ : ι → ℕ) (v : ∀ i, Fits (x i) (N₀ i) (H₀ i))
local notation "Λ" => fun i => cost (N₀ i) (H₀ i)
include v

theorem money : Budget (Λ) := fun i => Limit.pos (v i)
theorem span (i : ι) : ((x i).width:ℝ) ≤ cost (N₀ i) (H₀ i) := Limit.width (v i)

theorem pay_index (left : Bool) {Y : Rig F → Grid F} (u : Fixed F Y) :
    Paid F x (fun i => (x i).reindex left (Y (x i))) (Λ) := by
  have a := Fixed.var (F:=F) (X:=Rig F)
  have m (i : ι) : ((x i).rows:ℝ) ≤ cost (N₀ i) (H₀ i) ∧
      ((x i).width:ℝ) ≤ cost (N₀ i) (H₀ i) ∧
      ((x i).rows:ℝ)*(x i).width ≤ cost (N₀ i) (H₀ i) :=
    ⟨Limit.size (v i),Limit.width (v i),Limit.area (v i)⟩
  cases left
  · exact pay_ungrid x (money x N₀ H₀ v) m a.fst.fst.fst a.fst.fst.snd a.fst.snd.fst u
  exact pay_grid x (money x N₀ H₀ v) m a.fst.fst.fst a.fst.fst.snd a.fst.snd.fst u

def mask (x : Rig F) (left : Bool) :=
  let m := Retie.lit x.width x.rows
  if left then m else badge x.width x.direct m

theorem pay_mask (left : Bool) :
    Paid F x (fun i => (x i).mask left) (Λ) := by
  have b := money x N₀ H₀ v
  have j := Fixed.var (F:=F) (X:=Rig F)
  have h := Fixed.payTab j.fst.fst.fst
    (show Fixed F (fun _ : Rig F => false) by circuit)
    (show Fixed F (fun a : Rig F × ℕ => decide (a.2 < a.1.rows)) by circuit)
    x b (span x N₀ H₀ v)
  cases left
  · have y := Paid.input (F:=F) (a:=x) (T:=Λ)
    exact (y.pair h).seq (pay_badge (n:=fun y : Rig F × Mem Bool => y.1.width)
      (l:=fun y => y.1.direct) (m:=Prod.snd) _ b
      (span x N₀ H₀ v) (by circuit) (by circuit) (by circuit))
  exact h

theorem pay_moved (left : Bool) :
    Paid F x (fun i => (x i).moved left) (Λ) := by
  have b := money x N₀ H₀ v
  have hi := span x N₀ H₀ v
  have j := Fixed.var (F:=F) (X:=Rig F)
  have y := j.fst.fst.fst
  have z := j.fst.snd.fst
  have u := j.fst.snd.snd
  have r := (show Fixed F (fun x : Rig F => x.start) by circuit).paid x b
  have p := r.seq (Seed.pay_transform _ fun i => Limit.meter (v i))
  have a := pay_badge (m:=fun x : Rig F => x.tray.cut) x b hi y z (by circuit)
  have o := pay_labels (r:=fun x : Rig F => x.tray.owner) x b hi y z u (by circuit)
  have fees := y.payTab (show Fixed F (fun _ : Rig F => (0:ℤ)) by circuit)
    (show Fixed F (fun x : Rig F × ℕ => x.1.tray.fee (x.1.direct x.2)) by circuit) x b hi
  have i₀ := pay_index x N₀ H₀ v left (Y:=fun x => x.tray.board.2.2) (by circuit)
  have g := (y.paid x b).pair ((pay_mask x N₀ H₀ v left).pair i₀)
  have f := ((g.pair fees).pair p).pair (o.pair a)
  cases left <;> exact f

theorem pay_physical (left : Bool) :
    Paid F x (fun i => (x i).physical left) (Λ) := by
  have b := money x N₀ H₀ v
  have r := (show Fixed F (fun x : Rig F => x.start) by circuit).paid x b
  have m := r.seq (Seed.pay_rewrite _ fun i => Limit.meter (v i))
  have d := (show Fixed F (fun x : Rig F => x.cuts) by circuit).paid x b
  exact ((pay_moved x N₀ H₀ v left).pair (d.pair m)).pair
    ((pay_index x N₀ H₀ v left (Y:=Rig.read) (by circuit)).pair
      (pay_index x N₀ H₀ v left (Y:=Rig.low) (by circuit)))

end Rig
end NR15.Flag.Macro.Migrate
