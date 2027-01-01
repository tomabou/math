import FastLDMI.Tier.Dues.Produce
import FastLDMI.Tier.Service.Sizes

/-! # A report with only the large matrix materialized at selection time -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Dues
open Surface Sectional Forced Visible Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}
  {z : Route.Locus t F} {M : Sq K m} {R : Matrix V V K}
  {X Y : Square K m k} {W : Rect K k m}
  {o : Adapt.Output K k m} {s₀ : Adapt.Stage K m}
  {f : Fin m → K} {q₀ : Fin m → ℤ}
  {Y₀ Y₁ Y₂ P Q L₀ L₁ E₀ : Sq K m}
  {v : Visible.Inputs K m k} {c : Fin m → Prop} {J : Matrix (Fin m) (Fin m) (Option K)}
  {w₀ : Reform.Archive K k m} {u₀ M₀ N₀ : ℕ} {C₀ B₀ S₀ T₀ ε : ℝ}
  {g₀ : MM.Kernels} {d₀ : MM.Bank}


open TimeSplit Sweep

def masked (t : Policy) (r : Axis V) (R : Matrix V V K)
    (p : Stream.Report V K r.len) : Stream.Report V K r.len :=
  {p with matrix := Focus.primary t r p.axis p.events R}

def report (t : Policy) (r : Axis V) (d : Bank) (H : ℕ) (R : Matrix V V K)
    (es : List (Traverse.Entry V K)) : Pulse (Stream.Report V K r.len) := do
  let f ← Pulse.vector es
  let e ← Stream.order r es
  let A ← Focus.dense t r e f d H R
  ref ⟨es,f,e,A⟩

theorem length (r : Axis V) (w : Walk t y p q es x a b) : es.length ≤ r.len := by
  have p := w.length.trans (Unroll.count_le _)
  rw [r.length_eq]
  omega

theorem report_spec (r : Axis V) (w : Walk t y p q es x a b)
    (v : t.limit = some H)
    (z : Regime d₀ ε C₀ H (Material.scale (GridSize r.len es.length)) u₀ M₀)
    (r₀ : u₀ ≤ M₀) (g : Alt R) :
    let h := report t r d₀ H R es
    h.val = masked t r R (Stream.finished r es R) ∧
      h.time ≤ Stream.reportPrice C₀ ε r.len es.length u₀ M₀ (a-p) (b-q) := by
  obtain ⟨x,u⟩ := Focus.dense_spec r _ w (Stream.order_packed r (Path.nested w)) v z r₀ g
  have k := length r w
  have b := Stream.order_time r es k
  simp only [report,bind_val,bind_time,ref_val,ref_time,vector_val,vector_time,x]
  refine ⟨rfl,?_⟩
  unfold Focus.loadFee at u
  unfold Stream.reportPrice
  nlinarith

end
end FastLDMI.Tier.Dues
