import FastLDMI.Tier.Stream.Pull

/-! # The initial grid and its contact convention -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Stream
open Polar Arbor Traverse Pulse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ} {x y : State V K} {t : Policy} {z : Traverse.View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Entry V K}
  {es : List (Entry V K)}

open MM MM.Schur Polar.Frontier
variable {m n k H : ℕ} {e : V ≃ Fin m} {u w : Fin n}
  {G : Sq K (m+n)} {xs ys : Material.Program K (m+n)}

open Material

variable {F : Jobs V K k} {i₀ j₀ : Fin k}

open Tier.Emit
variable {R : Matrix V V K}

def root (e : V ≃ Fin m) (R : Matrix V V K) := R.submatrix e.symm e.symm

def readRoot (e : V ≃ Fin m) (R : Matrix V V K) (i j : Fin (m+n)) : Pulse K := do
  let x ← physical i
  Pulse.cases x (fun _ => ref 0) fun p => do
    let y ← physical j
    Pulse.cases y (fun _ => ref 0) fun q => do
      let z ← ref e.symm
      let a ← read z p
      let b ← read z q
      let u ← Pulse.cell R a b
      fneg u

def seed (n : ℕ) (e : V ≃ Fin m) (R : Matrix V V K) :=
  Pulse.fill (ordinal (m+n)) (ordinal (m+n)) (readRoot e R)

section
omit [Fintype V] [DecidableEq V]

theorem readRoot_time (e : V ≃ Fin m) (R : Matrix V V K) (i j : Fin (m+n)) :
    (readRoot e R i j).time ≤ 48 := by
  have p := physical_time i
  have q := physical_time j
  simp only [readRoot,bind_time,cases_time,ref_time,Pulse.read,cell_time,fneg]
  split
  · omega
  split <;> omega

theorem seed_time (n : ℕ) (e : V ≃ Fin m) (R : Matrix V V K) :
    (Stream.seed n e R).time ≤ 64*(m+n+1)^2 := by
  have p := fill_time (ordinal (m+n)) (ordinal (m+n)) (readRoot_time e R)
  rw [ordinal_len] at p
  exact p.trans (by nlinarith)

theorem seed_decode (n : ℕ) (e : V ≃ Fin m) (R : Matrix V V K) :
    Pending.decode (Stream.seed n e R).val = Frontier.pad (Fin n) (-root e R) := by
  have p (j : Fin n) : ¬m+j.val < m := by omega
  ext i j
  cases i <;> cases j <;>
    simp [Pending.decode,Stream.seed,fill_val,readRoot,physical_val,p,cases_val,
      fneg,Pulse.read,Frontier.pad,root]

theorem root_alt (e : V ≃ Fin m) (a : Alt R) : Alt (root e R) :=
  ⟨fun _ => a.diag _,fun _ _ => a.skew _ _⟩

theorem seed_alt (n : ℕ) (e : V ≃ Fin m) (a : Alt R) : Alt (Stream.seed n e R).val := by
  have v : Alt (Pending.decode (Stream.seed n e R).val) := by
    rw [seed_decode]
    exact pad_alt _ (alt_neg (root_alt e a))
  constructor
  · intro i; obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i; exact v.diag _
  intro i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  exact v.skew _ _

theorem seed_reserve (k : ℕ) (e : V ≃ Fin m) (R : Matrix V V K) :
    Reserve (Stream.seed (k+k) e R).val ∅ k := by
  intro i _
  rw [seed_decode]
  exact ⟨notMem_empty _,notMem_empty _,by intro j; cases j <;> rfl,
    by intro j; cases j <;> rfl⟩

theorem seed_pull (n : ℕ) (e : V ≃ Fin m) (a : Alt R) :
    Pull (Pending.decode (Stream.seed n e R).val) ∅ (slide (root e R)) := by
  rw [seed_decode]
  have p := Pull.pad (Fin n) (alt_neg (root_alt e a))
  rw [neg_neg] at p
  exact p
end

def result (r : Axis V) (e : V ≃ Fin m) (F : Jobs V K k) (R : Matrix V V K) :=
  applyList (Stream.seed (k+k) e R).val (body r e F k le_rfl)

theorem result_pull (r : Axis V) (e : V ≃ Fin m) (a : Alt R)
    (w : ∀ i, Good (F i)) :
    Pull (Pending.decode (result r e F R)) (mandatory F k)
      (slide (root e R) * chain e F k le_rfl) := by
  have p := chain_pull r e F w k le_rfl (seed_pull _ e a) (seed_reserve k e R)
  rw [Finset.union_empty] at p
  exact p

end
end FastLDMI.Tier.Stream
