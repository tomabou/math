import FastLDMI.Tier.Stream.Ordinary

/-! # Mandatory axes for a changed packet and one trial axis otherwise -/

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


def beginCode (e : V ≃ Fin m) (s : Entry V K) (w u : Fin n) : Program K (m+n) :=
  match s.frame with
  | none => [.add (Pending.link K (e s.item.hub) u)]
  | some v => Tier.Emit.sectionCode s.deck e s.item.hub v w u

def other (m : ℕ) (u : Fin n) : Pulse (Fin (m+n)) :=
  (plus m u.val).verified (P:=fun v => v = m+u.val) rfl
    fun v r => ref ⟨v,r.trans_lt (Nat.add_lt_add_left u.isLt m)⟩

def prepend (r : Axis V) (e : V ≃ Fin m) (s : Entry V K) (w u : Fin n)
    (tail : Program K (m+n)) : Pulse (Program K (m+n)) := do
  let a ← ref s.frame
  let x ← ref s.item
  let h ← ref x.hub
  Pulse.cases a (fun _ => do
    let f ← ref e.toFun
    let j ← read f h
    let k ← ref (Fin.castAdd n j)
    let v ← other m u
    let p ← ref (1 : K)
    let y ← ref (Ink.mk k v p)
    let t ← ref (Instruction.add y)
    Pulse.cons t tail) fun f => do
      let y ← ref s.deck
      Tier.Emit.emit r y e h f w u tail

omit [Fintype V] in
theorem prepend_val (r : Axis V) (e : V ≃ Fin m) (s : Entry V K) (w u : Fin n)
    (tail : Program K (m+n)) :
    (prepend r e s w u tail).val = beginCode e s w u ++ tail := by
  simp only [prepend,bind_val,ref_val,cases_val,Pulse.read,Pulse.cons,beginCode,
    Tier.Emit.emit_val]
  cases s.frame <;> rfl

theorem history (s : Entry V K) (e : V ≃ Fin m) (v : Batch.Frame V K) :
    (Tier.Emit.history s.deck e s.item.hub v).size =
      Inventory.width (s.deck.part s.item.hub) v.disk := by
  rw [Inventory.width_size]
  unfold Batch.Frame.collect
  split <;> rfl

theorem prepend_time (r : Axis V) (e : V ≃ Fin m) (s : Entry V K) (w u : Fin n)
    (tail : Program K (m+n)) :
    (prepend r e s w u tail).time ≤
      64+2048*((m+n+1)*s.charge.1+s.charge.2) := by
  simp only [prepend,bind_time,ref_time,ref_val,cases_time,Pulse.read,Pulse.cons,other,verified_time,plus]
  unfold Entry.charge
  cases s.frame with
  | none => simp
  | some v =>
    have a := Tier.Emit.emit_time r s.deck e s.item.hub v w u tail
    rw [history s,Inventory.component_size,Nat.add_comm (Inventory.width _ _) 1] at a
    dsimp only
    omega

theorem head_size (e : V ≃ Fin m) (s : Entry V K) (w u : Fin n) :
    let xs := beginCode e s w u
    Legal xs 0 ∧ Material.width xs = breadth xs ∧
      breadth xs ≤ 4*s.charge.1 ∧ xs.length ≤ s.charge.2+5 := by
  unfold beginCode Entry.charge
  cases s.frame with
  | none =>
    have a := Pending.add_shape [Pending.link K (e s.item.hub) u]
    exact ⟨a.1,rfl,le_rfl,by change 1 ≤ 5; decide⟩
  | some v =>
    obtain ⟨a,b,c,d⟩ := Tier.Emit.measured s.deck e s.item.hub v w u
    rw [history s] at c
    rw [history s] at b
    rw [Inventory.component_size] at d
    exact ⟨a,b.trans c.symm,by dsimp only; omega,le_of_eq d⟩

def primary (e : V ≃ Fin m) (s : Entry V K) : Polar.Change (Fin m) K :=
  match s.frame with
  | none => 1
  | some v => (Tier.Emit.enlarged s.deck e s.item.hub (v.collect s.item.hub)).change

def activate (s : Entry V K) (w u : Fin n) (E : Finset (Fin n)) :=
  match s.frame with
  | none => E
  | some _ => insert u (insert w E)

def trial (e : V ≃ Fin m) (s : Entry V K) (G : Sq K (m+n)) :=
  turn K {e s.item.hub} * slide (-core (Pending.decode G))

omit [Fintype V] in
theorem head_pull (e : V ≃ Fin m) (a : Good s)
    {E : Finset (Fin n)} {T : Polar.Change (Fin m) K} (v : Pull (Pending.decode G) E T)
    (d : w ∉ E) (k : u ∉ insert w E) (b : ∀ j, Pending.decode G (inr u) j = 0) :
    let D := Pending.decode (applyList G (beginCode e s w u))
    Pull D (activate s w u E) (T * primary e s) ∧
      Pull D {u} (trial e s G * primary e s) := by
  unfold activate primary beginCode
  cases g : s.frame with
  | none =>
    have l : u ∉ E := fun m => k (mem_insert_of_mem m)
    simp only [Matrix.mul_one,applyList,List.foldl_cons,List.foldl_nil,
      Instruction.apply,Pending.decode_link]
    exact ⟨v.ignore l _,Pull.probe b v.alt _⟩
  | some f =>
    obtain ⟨_,_,_,_,_,p⟩ := a.receipt f g
    have q := Tier.Emit.pull p e v d k
    simpa only [trial,Matrix.mul_assoc] using q

end
end FastLDMI.Tier.Stream
