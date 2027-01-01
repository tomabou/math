import FastLDMI.Tier.Stream.Cost
import FastLDMI.Tier.Stream.Seed

/-!
# Materializing an opened upper forest

The only dense allocation is the complete physical plus auxiliary grid.
Every event with a held record pays for its additional columns and for
the square of its original region out of the two traversal accounts.
-/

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

structure Report (V K : Type) (m : ℕ) where
  tape : List (Entry V K)
  events : Jobs V K tape.length
  axis : V ≃ Fin m
  matrix : Square K m tape.length

def widthGrid (k : ℕ) (e : V ≃ Fin m) (R : Matrix V V K) : Pulse (Square K m k) := do
  (plus k k).verified (P:=fun a => a = k+k) rfl fun j p =>
    Eq.mp (congrArg (fun n => Pulse (Sq K (m+n))) p) (Stream.seed j e R)

def buildReport (r : Axis V) (d : Bank) (H : ℕ) (R : Matrix V V K)
    (es : List (Entry V K)) : Pulse (Report V K r.len) := do
  let f ← vector es
  let e ← order r es
  let G ← widthGrid es.length e R
  let A ← Stream.process r e d H es G
  ref ⟨es,f,e,A⟩

omit [Fintype V] [DecidableEq V] in
theorem widthGrid_val (k : ℕ) (e : V ≃ Fin m) (R : Matrix V V K) :
    (widthGrid k e R).val = (Stream.seed (k+k) e R).val := by
  rfl

omit [Fintype V] [DecidableEq V] in
theorem widthGrid_time (k : ℕ) (e : V ≃ Fin m) (R : Matrix V V K) (u : k ≤ m) :
    (widthGrid k e R).time ≤ 1024*(m+1)^2 := by
  have t := seed_time (k+k) e R
  change 4+(Stream.seed (k+k) e R).time ≤ _
  nlinarith

def finished (r : Axis V) (es : List (Entry V K)) (R : Matrix V V K) : Report V K r.len :=
  let e := (order r es).val
  ⟨es,es.get,e,result r e es.get R⟩

def reportPrice (C ε : ℝ) (m k u M a b : ℕ) :=
  1280*(m+1)^2+issuePrice m a b+materialPrice C ε m k u M a b

theorem report (r : Axis V) (w : Walk t y p q es x a b) (g : Alt R)
    (v : Stream.Reach V t H)
    (z : Regime d ε C H (Material.scale (GridSize r.len es.length)) u₀ M₀) (r₀ : u₀ ≤ M₀) :
    let h := buildReport r d H R es
    h.val = finished r es R ∧
    h.time ≤ reportPrice C ε r.len es.length u₀ M₀ (a-p) (b-q) := by
  let e := (order r es).val
  have k : es.length ≤ r.len := by
    rw [r.length_eq]
    have p := w.length.trans (Unroll.count_le _); omega
  have c := order_time r es k
  have f := widthGrid_time es.length e R k
  obtain ⟨h,b⟩ := paid r e w (order_packed r (Path.nested w)) v z r₀ (seed_alt _ e g)
  simp only [buildReport,bind_time,bind_val,ref_time,ref_val,vector_val,vector_time,
    widthGrid_val,finished,result]
  unfold e at f h b
  exact ⟨by rw [h],by unfold reportPrice; nlinarith⟩

theorem finished_pull (r : Axis V) (w : Walk t y p q es x a b) (g : Alt R) :
    let j := finished r es R
    Pull (Pending.decode j.matrix) (mandatory j.events j.tape.length)
      (slide (root j.axis R) * chain j.axis j.events j.tape.length le_rfl) ∧
      (mandatory j.events j.tape.length).card ≤ 2*(a-p) := by
  have t := mandatory_card es.get es.length
  rw [set_all,sum_get es (fun s => s.charge.1)] at t
  refine ⟨result_pull r (order r es).val g (F:=es.get)
    (fun i => Path.records w _ (es.get_mem i)),?_⟩
  rw [w.paid.1,Nat.add_sub_cancel_left]
  exact t

end
end FastLDMI.Tier.Stream
