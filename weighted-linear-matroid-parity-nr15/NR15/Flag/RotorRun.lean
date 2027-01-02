import NR15.Flag.RotorCost

/-! External traversal of a compiled segment. The input and output
probe addresses coincide, but can be arbitrary natural names. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Rotor
open NR53 NR15.Run NR15.Root.Flag Numerical Finset
open NR15.Flag.Ordered Bundle Script
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {n m i j l k h a b w u v r t o : ℕ} {e : Bool} {δ : ℝ}
    {ι : Type*} {T : ι → ℝ}
    {U V : Bundle.Packet}

variable {x y : Reel F} {z : Params} {G : Grid F}

open Dyad
variable {J : Job F}


theorem paid_result (pos : 0 < δ) {A : ι → Job F}
    {N R D P Q V₀ : ι → ℕ}
    (s : ∀ i, Sound (A i).1 (R i))
    (u : ∀ i, Sized (A i).1 (A i).2.1 (N i) (R i))
    (b : ∀ i, (A i).2.1.1.1*R i ≤ D i*P i)
    (c : ∀ i, N i * (A i).2.1.2.1 ≤ D i*Q i)
    (d : ∀ i, Debt.owed (book (A i).1 (A i).2.1) (P i) (Q i) ≤ V₀ i) :
    Paid F A (result ∘ A) (fun i => charge δ (A i).1 (A i).2.1 (R i) (D i) (V₀ i)) := by
  have p := fun i => minimum (δ:=δ) (x:=(A i).1) (z:=(A i).2.1) (r:=R i) (u:=D i) (v:=V₀ i)
  have k := Debt.pay (a:=plan ∘ A) pos (fun i => (s i).fit (u i)) b c d
  refine (paid_plan (fun i => (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (p i))
    (fun i => (le_add_of_nonneg_left zero_le_one).trans (p i))).seq ?_
  exact k.mono (fun i => add_le_add (small (J:=A i) (s i)) le_rfl)

def works (x : Frame F) (n : ℕ) (e : Bool) (G H : Mem F) :=
    Journal.Effect x.2.1.1 n x.2.1.2.1 (Script.marked x.1) x.2.2 e G H

def Valid (J : Job F) (W : ℕ → Grid F) :=
    J.2.2.2 = W 0 ∧ ∀ t < J.1.1, ∀ i < J.2.1.1.1,
      let q := visit J.1.1 J.2.2.1 t
      let j := J.2.1.1.2 i
      works (J.1.2 q) J.2.1.2.2 J.2.2.1 (W t j) (W (t+1) j)

variable {W : ℕ → Grid F}

theorem Valid.each (v : Valid J W) : Journal.Each (plan J) W := by
  intro t h i l
  let q := visit J.1.1 J.2.2.1 t
  have u : q < J.1.1 := visit_lt h
  have p : (fun i => Journal.live (book J.1 J.2.1) i q) = Script.marked (J.1.2 q).1 := by
    funext i
    exact propext (live.trans (and_iff_right u))
  have k : Journal.key (book J.1 J.2.1) q = (J.1.2 q).2.1.2.1 := by
    funext i
    rw [Journal.key,recorded u]
  let j := J.2.1.1.2 i
  change Journal.Effect (Journal.record (book J.1 J.2.1) q).1 J.2.1.2.2
    (Journal.key (book J.1 J.2.1) q) (fun i => Journal.live (book J.1 J.2.1) i q)
    (queries J.1 q) J.2.2.1 (W t j) (W (t+1) j)
  rw [recorded u,p,k,asked u]
  exact v.2 _ h _ l

theorem Valid.result_at (v : Valid J W) (s : Sound J.1 r) (u : Sized J.1 J.2.1 n r)
    (l : i < J.2.1.1.1) : result J (J.2.1.1.2 i) = W J.1.1 (J.2.1.1.2 i) :=
  v.each.execute v.1 (s.fit u) l

end NR15.Flag.Rotor

