import FastLDMI.Tier.Stream.Report

/-! # One call on a physical store, directory and cutoff -/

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

open TimeSplit Sweep
variable {ε C : ℝ} {d : Bank} {u₀ M₀ : ℕ} {R : Matrix V V K}
  {U : Store V K}


structure Output (r : Axis V) (t : Policy) (U : Store V K) (Y : Bin V K) (a b : ℕ)
    (y : State V K) (j : Report V K r.len) (p q : ℕ) : Prop where
  walk : Walk t y p q j.tape (beginFrom U Y) a b
  records : j.events = j.tape.get
  intervals : ∀ i, Packed j.axis (j.events i)
  material : j.matrix = result r j.axis j.events U.B
  equations : Pull (Pending.decode j.matrix) (mandatory j.events j.tape.length)
    (slide (root j.axis U.B) * chain j.axis j.events j.tape.length le_rfl)
  axes : (mandatory j.events j.tape.length).card ≤ 2*(a-p)

def settings (d : Bank) (C ε : ℝ) (m H u M : ℕ) :=
  0 < m ∧ Regime d ε C H (Material.scale (GridSize m m)) u M ∧ u ≤ M

theorem smaller (z : settings d C ε m H u₀ M₀) (g : k ≤ m) :
    Regime d ε C H (Material.scale (GridSize m k)) u₀ M₀ := by
  obtain ⟨p,w,_⟩ := z
  have t : Material.scale (GridSize m k) ≤ Material.scale (GridSize m m) := by
    unfold Material.scale GridSize; omega
  exact ⟨w.bank,w.ep,by unfold Material.scale GridSize; omega,w.up,
    w.ordinary.imp_right t.trans,w.general.imp t.trans t.trans⟩

variable [DecidableEq K]
def expand (r : Axis V) (d : Bank) (H : ℕ) (t : Policy) (U : Store V K) (Y : Bin V K) :
    Pulse (State V K × Report V K r.len) := do
  let u ← Traverse.run r t U Y
  let y ← fst u
  let s ← snd u
  let g ← ref U.toBed
  let B ← ref g.B
  let j ← buildReport r d H B s
  join y j

def openingPrice (C ε : ℝ) (m k u M a b : ℕ) :=
  544*(m+1)^2 + reportPrice C ε m k u M a b

theorem expand_spec (r : Axis V) (i : t.within 0) (c : Cache P Y All U M)
    (f : Inventory.Account t.threshold Y All a b)
    (v : Stream.Reach V t H)
    (z : settings d C ε r.len H u₀ M₀) :
    let w := Stream.expand r d H t U Y
    ∃ p q, Output r t U Y a b w.val.1 w.val.2 p q ∧
      w.time ≤ openingPrice C ε r.len w.val.2.tape.length u₀ M₀ (a-p) (b-q) := by
  let x := Traverse.run r t U Y
  obtain ⟨p,q,w⟩ := run_spec r i c f
  have h : x.val.2.length ≤ r.len := by
    have u := w.length.trans (Unroll.count_le _)
    rw [r.length_eq]
    unfold x; omega
  have g : Alt U.B := ⟨fun i => c.diag _ trivial,fun _ _ => c.skew _ _ trivial trivial⟩
  obtain ⟨e,t₀⟩ := report r w g v (smaller z h) z.2.2
  have k := run_time r t U Y
  obtain ⟨y,l⟩ := finished_pull r w g
  simp only [Stream.expand,bind_val,bind_time,ref_time,ref_val,Pulse.fst,Pulse.snd,Pulse.join,e]
  refine ⟨p,q,⟨w,rfl,fun j => order_packed r (Path.nested w) _ (List.get_mem _ j),rfl,y,l⟩,?_⟩
  simp only [openingPrice,finished]
  nlinarith

end
end FastLDMI.Tier.Stream
