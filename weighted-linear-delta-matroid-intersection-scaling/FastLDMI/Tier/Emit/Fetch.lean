import FastLDMI.Tier.Emit.Effect

/-!
# Reading a previously held node

The fresh-branch arguments of the directory lookup are unused at a
held node. They are supplied as references to already existing tables.
No dense initialization is needed on this path.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Emit
open Polar Arbor Polar.Frontier Batch
noncomputable section
open MM MM.Schur
variable {V K : Type} [Field K] [DecidableEq V] {m n k p : ℕ}
  {x : Deck V K} {v : Frame V K} {h : V} {e : V ≃ Fin m}
  {f : Fin p → Fin m} {g : Fin k → Fin m} {a b i j : Fin m}
  {w u : Fin n} {P P₀ : Book V K} {M A N : Polar.Change V K} {l : ℤ}
variable {d : Disk V K} {Y : Bin V K}

open Pulse Material
variable {xs : Program K (m+n)}


variable [DecidableEq K] {b₀ : Bed V K} {k₀ : V → Twig V K} {s : V → K}

def fetchFrame (r : Axis V) (x : Deck V K) (h : V) : Pulse (Option (Frame V K)) := do
  let a ← ref x.H
  let b ← ref x.H
  let t ← ref x.roots
  start r x a b t h

def deliver (r : Axis V) (x : Deck V K) (e : V ≃ Fin m) (h : V)
    (w u : Fin n) (xs : Program K (m+n)) : Pulse (Program K (m+n)) := do
  let a ← fetchFrame r x h
  Pulse.cases a (fun _ => ref xs) fun v => emit r x e h v w u xs

theorem fetchFrame_time (r : Axis V) (x : Deck V K) (h : V) :
    (fetchFrame r x h).time ≤ 144+r.len*37 := by
  have := start_time r x x.H x.H x.roots h
  simp only [fetchFrame,bind_time,ref_time,ref_val]
  omega

theorem fetchFrame_val (r : Axis V) (y : h ∈ x.roots) (p : x.nodes h = .fork l s b₀ k₀)
    (pin : Pinned (x.bins h) (x.part h) h) (a : (x.bins h).read h = some d) :
    (fetchFrame r x h).val = some ⟨d,some s,(x.bins h).under h,l⟩ := by
  simp only [fetchFrame,bind_val,ref_val,start,Pulse.read,bit,test_val,decide_eq_true_eq,
    y,if_true,p]
  change (Batch.visit r h x.group (x.bins h) x.q (l,s,b₀,k₀) x.H x.H x.roots).val = _
  rw [Batch.visit,bind_val,test_val,if_pos ((detect_correct ..).mpr pin)]
  exact reuse_val a

theorem deliver_val (r : Axis V) (e : V ≃ Fin m) (w u : Fin n) (xs : Program K (m+n))
    (a : (fetchFrame r x h).val = some v) :
    (deliver r x e h w u xs).val = sectionCode x e h v w u ++ xs := by
  rw [deliver,bind_val,a]
  exact emit_val r x e h v w u xs

theorem deliver_time [Fintype V] (r : Axis V) (e : V ≃ Fin m) (w u : Fin n)
    (xs : Program K (m+n)) (a : (fetchFrame r x h).val = some v) :
    (deliver r x e h w u xs).time ≤
      2304*((m+n+1)*((history x e h v).size+1)+(component x e h).size^2) := by
  have y := fetchFrame_time r x h
  rw [Axis.length_eq,Fintype.card_congr e,Fintype.card_fin] at y
  have c := emit_time r x e h v w u xs
  have p : m+1 ≤ (m+n+1)*((history x e h v).size+1) :=
    (show m+1 ≤ m+n+1 by omega).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  rw [deliver,bind_time,a]
  simp only [Pulse.cases]
  omega

theorem fetched (r : Axis V) (y : h ∈ x.roots)
    (p : x.nodes h = .fork l s b₀ k₀)
    (z : Stored P (x.bins h) (x.part h) h x.q M (x.nodes h))
    (pin : Pinned (x.bins h) (x.part h) h) :
    ∃ v, (fetchFrame r x h).val = some v ∧ v.length = l ∧
      ∃ P₀ A N, File P P₀ v.under (x.part h) h x.q M l (v.collect h) A N := by
  obtain ⟨d,P₀,A,N,b,w⟩ := z.separate p pin
  exact ⟨_,fetchFrame_val r y p pin b.entry,rfl,P₀,A,N,b.file w⟩
end
end FastLDMI.Tier.Emit
