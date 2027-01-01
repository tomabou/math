import FastLDMI.Tier.Dues.Report

/-! # Selection-time opening with a full mathematical report as a witness -/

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


variable [DecidableEq K] {U : Store V K} {Y₁ : Bin V K} {P₁ : Book V K} {M₁ : Polar.Change V K}

def expand (r : Axis V) (d : Bank) (H : ℕ) (t : Policy) (U : Store V K) (Y : Bin V K) :
    Pulse (Traverse.State V K × Stream.Report V K r.len) := do
  let u ← Focus.run r t U Y
  let y ← fst u
  let s ← snd u
  let g ← ref U.toBed
  let B ← ref g.B
  let j ← report t r d H B s
  Pulse.join y j

def opening (C ε : ℝ) (m k u M a b : ℕ) :=
  880*(m+1)^2 + Stream.reportPrice C ε m k u M a b

theorem opened {x y s n : ℕ} (h : x ≤ 820*(n+1)^2) (v : y ≤ s) :
    x+1+(1+1+1+(1+1+1+(1+1+(1+1+(y+1+(1+1+2))))) ) ≤ 880*(n+1)^2+s := by
  have : 0 < (n+1)^2 := by positivity
  omega

theorem expand_spec (r : Axis V) (i : t.within 0) (c : Cache P₁ Y₁ All U M₁)
    (f : Inventory.Account t.threshold Y₁ All a b) (v : t.limit = some H)
    (z : Stream.settings d₀ C₀ ε r.len H u₀ M₀) :
    let w := expand r d₀ H t U Y₁
    ∃ j p q, Stream.Output r t U Y₁ a b w.val.1 j p q ∧ Focus.Sorted t j.tape ∧
      w.val.2 = masked t r U.B j ∧
      w.time ≤ opening C₀ ε r.len j.tape.length u₀ M₀ (a-p) (b-q) := by
  obtain ⟨p,q,w,o⟩ := Focus.run_spec r i c f
  have g : Alt U.B := ⟨fun i => c.diag _ trivial,fun _ _ => c.skew _ _ trivial trivial⟩
  obtain ⟨e,t₀⟩ := report_spec r w v (Stream.smaller z (length r w)) z.2.2 g
  have k := Focus.run_time r t U Y₁
  obtain ⟨y,l⟩ := Stream.finished_pull r w g
  simp only [expand,bind_val,bind_time,ref_time,ref_val,Pulse.fst,Pulse.snd,Pulse.join,e]
  refine ⟨Stream.finished r _ _,p,q,⟨w,rfl,
    fun j => Stream.order_packed r (Path.nested w) _ (List.get_mem _ j),rfl,y,l⟩,o,rfl,?_⟩
  exact opened k t₀

end
end FastLDMI.Tier.Dues
