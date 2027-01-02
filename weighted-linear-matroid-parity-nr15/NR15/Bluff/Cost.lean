import NR15.Bluff.Def

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bluff


open NR53 NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run NR15.Ledge
open NR53.Phys.Bands.Level (boundary depth)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d l j r t b : ℕ}
  {x : Cabinet F} {i z : Fin n} {Z : Set (Fin n)} {s : Ids} {f : Mem Bool}
  {I : Type*} {X Y : Type} {a : I → X} {T U V : I → ℝ} {p : I → Cabinet F}
  {h : I → Ids} {c k e : I → ℕ} {o : I → Mem ℕ}
set_option maxHeartbeats 700000

abbrev Top (F : Type) := Cabinet F × ℕ × Ids
abbrev Bottom (F : Type) := Cabinet F × ℕ × ℕ × ℕ

def probe (x : Cabinet F) (r : ℕ) : ℝ := logFactor (depth x r+1)
theorem probe_ok (x : Cabinet F) (r : ℕ) : 1 ≤ probe x r := by
  unfold probe
  exact_mod_cast logFactor_pos _

theorem peak_paid (bt : Budget T) (le : ∀ i, (h i).1 * probe (p i) (k i) ≤ T i) :
    Paid F (fun i => (p i,k i,h i)) (fun i => peak (p i) (k i) (h i)) T := by
  let m := fun i => (h i).1
  let B := fun i => probe (p i) (k i)
  let s := fun i => scan 0 (fun j t => max t (boundary (p i) (k i) ((h i).2 j)))
  have b : Budget B := fun _ => probe_ok _ _
  apply Paid.loop (s:=s) (n:=m) bt b 1 (by simpa using le)
    (Fixed.var.snd.snd.fst.paid _ bt) ((Fixed.num 0).paid _ bt)
  let q := fun j : Tick m => (((p j.1,k j.1,h j.1),j.2.val),s j.1 j.2.val)
  have y := b.pull (Sigma.fst (β:=fun i => Fin (m i)))
  have a₀ : Fixed F (fun r : (Top F × ℕ) × ℕ => (r.1.1.1,r.1.1.2.1,r.1.1.2.2.2 r.1.2)) := by circuit
  have a₁ := (a₀.paid q y).seq (Level.paid_boundary (I:=Tick m)
    (fun j => p j.1) (fun j => k j.1) (fun j => (h j.1).2 j.2.val))
  have a₂ : Fixed F (fun r : ℕ × ℕ => max r.1 r.2) := by circuit
  exact ((Fixed.var.snd.paid q y).pair a₁).thenFixed a₂ y

theorem base_paid (bt : Budget T) (le : ∀ i, e i * probe (p i) (k i) ≤ T i) :
    Paid F (fun i => (p i,k i,c i,e i)) (fun i => base (p i) (k i) (c i) (e i)) T := by
  let B := fun i => probe (p i) (k i)
  let s := fun i => scan (depth (p i) (k i))
    (fun j t => if c i < boundary (p i) (k i) j then min t (boundary (p i) (k i) j) else t)
  have b : Budget B := fun _ => probe_ok _ _
  apply Paid.loop (s:=s) (n:=e) bt b 1 (by simpa using le)
    (Fixed.var.snd.snd.snd.paid _ bt)
    ((Level.fixed_depth Fixed.var.fst Fixed.var.snd.fst).paid _ bt)
  let q := fun j : Tick e => (((p j.1,k j.1,c j.1,e j.1),j.2.val),s j.1 j.2.val)
  have y := b.pull (Sigma.fst (β:=fun i => Fin (e i)))
  have a₀ : Fixed F (fun r : (Bottom F × ℕ) × ℕ => (r.1.1.1,r.1.1.2.1,r.1.2)) := by circuit
  have a₁ := (a₀.paid q y).seq (Level.paid_boundary (I:=Tick e)
    (fun j => p j.1) (fun j => k j.1) (fun j => j.2.val))
  have a₂ : Fixed F (fun r : ((Bottom F × ℕ) × ℕ) × ℕ =>
      if r.1.1.1.2.2.1 < r.2 then min r.1.2 r.2 else r.1.2) := by circuit
  exact (Paid.input.pair a₁).thenFixed a₂ y


end NR15.Bluff
