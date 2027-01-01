import FastLDMI.Tier.Stream.Certificate

/-! # Computing a common interval order on all physical axes -/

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

def Packed (e : V ≃ Fin m) (s : Entry V K) :=
  ∀ i j k, i ≤ j → j ≤ k → e.symm i ∈ s.item.scope →
    e.symm k ∈ s.item.scope → e.symm j ∈ s.item.scope

section
omit [Field K] [Fintype V]

def items (es : List (Entry V K)) (i : Fin es.length) : Unroll.Event V K := (es.get i).item

def copy (es : List (Entry V K)) : Pulse (Fin es.length → Unroll.Event V K) := do
  let y ← vector es
  tab (Tier.Emit.ordinal es.length) fun i => do
    let s ← read y i
    ref s.item

omit [DecidableEq V] in
theorem copy_time (es : List (Entry V K)) :
    (copy es).time ≤ 12+es.length*17 := by
  have j := tab_le (Tier.Emit.ordinal es.length)
    (p:=fun i => do
      let s ← read (vector es).val i
      ref s.item) (n:=5) (fun i => le_rfl)
  rw [Tier.Emit.ordinal_len] at j
  rw [copy,bind_time,vector_time]
  omega

omit [DecidableEq V] in
theorem copy_val (es : List (Entry V K)) : (copy es).val = items es := by
  simp only [copy,bind_val,vector_val,tab_val,Pulse.read,ref_val]
  rfl

def order (r : Axis V) (es : List (Entry V K)) := do
  let y ← copy es
  OrderTape.index r y

theorem order_time (r : Axis V) (es : List (Entry V K)) (j : es.length ≤ r.len) :
    (order r es).time ≤ 128*(r.len+1)^2 := by
  have k := OrderTape.index_time r (copy es).val j
  have p := copy_time es
  rw [order,bind_time]
  nlinarith

open OrderTape

theorem order_packed (r : Axis V) (f : es.Pairwise Uniform) :
    ∀ s ∈ es, Packed (order r es).val s := by
  let v := items es
  have h := steps_induction r.indices (OrderTape.partition v) (fun t l =>
      ∀ i : Fin es.length, i.val < t → Interval l (v i).scope)
    (fun _ c => (Nat.not_lt_zero _ c).elim)
    (fun j l p i z => by
      rw [partition_val]
      rcases (show i ≤ j from Nat.le_of_lt_succ z).eq_or_lt with rfl|t
      · exact sorted _ _
      exact retain (p i t) (List.pairwise_iff_get.mp f i j t)) (le_refl es.length)
  intro s g i j k a b u w
  obtain ⟨z,rfl⟩ := List.mem_iff_get.mp g
  rw [order,bind_val,copy_val,index,verified_val,arrays_val] at u w ⊢
  have v := h z z.isLt
  exact v.atIndex a b u w
end

end
end FastLDMI.Tier.Stream
