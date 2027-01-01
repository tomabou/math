import FastLDMI.Tier.Inventory.Groups

/-! # Simultaneous deposits for disjoint components -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Inventory
open Polar Arbor Batch
noncomputable section

variable {V K U : Type} [DecidableEq V] [Fintype V]
  {C D L R : V → Prop} {Y Z : Bin V K} {d : Disk V K}
  {i j h : V} {m a b p q : ℕ}

variable {x : Deck V K} {v : Frame V K} {F : Draft V K} {r : Axis V}
    {n : ℕ} {e : V ≃ Fin n}

variable {S : Finset V}

def UpdateBound (m : ℕ) (x : Deck V K) (Y Z : Bin V K) (h : V) :=
  ∀ a b, Account m Y (x.part h) a b →
    ∃ c d, Account m Z (x.part h) c d ∧ c ≤ a+2 ∧ d ≤ b+(size (x.part h))^2

theorem account_class (t : Compatible x Y) (z : Account m Y (classOf x S) a b)
    (v : ∀ h ∈ S, UpdateBound m x Y Z h) :
    ∃ c d, Account m Z (classOf x S) c d ∧ c ≤ a+2*S.card ∧ d ≤ b+sumSquare x S := by
  induction S using Finset.induction_on generalizing a b with
  | empty =>
    exact ⟨0,0,.vacant _ _ (by simp [classOf]),Nat.zero_le _,Nat.zero_le _⟩
  | @insert h S u ih =>
    have s := class_insert x u
    obtain ⟨a₁,b₁,a₂,b₂,y,r,i,j⟩ := z.partition s (t.part h)
    obtain ⟨c,d,f,p,q⟩ := v h (mem_insert_self ..) _ _ y
    obtain ⟨c',d',f',p',q'⟩ := ih r fun i e => v i (mem_insert_of_mem e)
    rw [card_insert_of_notMem u,sumSquare,sum_insert u]
    unfold sumSquare at q'
    exact ⟨_,_,.join s f f',by omega,by omega⟩

theorem account_update (t : Compatible x Y) (z : Account m Y All a b)
    (same : ∀ h ∉ S, SameBank (x.part h) Y Z)
    (v : ∀ h ∈ S, UpdateBound m x Y Z h) :
    ∃ c d, Account m Z All c d ∧ c ≤ a+2*S.card ∧ d ≤ b+sumSquare x S := by
  let C := classOf x S
  have e : DisjointUnion All C (fun i => ¬C i) :=
    ⟨fun i => iff_of_true trivial (Classical.em _),fun _ p n => n p⟩
  obtain ⟨a₁,b₁,a₂,b₂,f,g,w,u⟩ := z.partition e (t.cl S)
  have y : SameBank (fun i => ¬C i) Y Z :=
    fun i h => same (x.group i) h i rfl
  obtain ⟨c,d,a,p,q⟩ := account_class t f v
  exact ⟨_,_,.join e a (g.same y),by omega,by omega⟩

variable [Field K] [DecidableEq K]

structure Ready (m : ℕ) (x : Deck V K) (Y : Bin V K) : Prop where
  consistent : Compatible x Y
  old : ∀ h, SameBank (x.part h) Y (x.bins h)
  valid : ∀ h ∈ x.roots, ∃ P M l s B u,
    Stored P (x.bins h) (x.part h) h x.q M (x.nodes h) ∧ x.nodes h = .fork l s B u
  large : ∀ h ∈ x.roots, m ≤ size (x.part h)
  next : ∀ h ∈ x.roots, x.part h (x.next h)

def renew (r : Axis V) (x : Deck V K) : Pulse (Bin V K × (V → Twig V K)) := do
  let y ← rollup r x
  let m ← Pulse.fst y
  let u ← Pulse.snd y
  let z ← mix r x m
  Pulse.join z u

theorem renew_time (r : Axis V) (x : Deck V K) :
    (renew r x).time ≤ 2304*(r.len+1)^2 := by
  have a := rollup_time r x
  have b := mix_time r x (rollup r x).val.1
  simp only [renew,Pulse.bind_time,Pulse.fst,Pulse.snd,Pulse.join]
  nlinarith

theorem renew_val (r : Axis V) (x : Deck V K) :
    (renew r x).val = ((mix r x (rollup r x).val.1).val,(rollup r x).val.2) := by
  simp only [renew,Pulse.bind_val,Pulse.fst,Pulse.snd,Pulse.join]

theorem renew_account (r : Axis V) (w : Ready m x Y) (z : Account m Y All a b)
    (n : Fintype.card V ≤ m^2) (s : 0 < m) :
    ∃ c d, Account m (renew r x).val.1 All c d ∧
      c ≤ a+2*m ∧ d ≤ b+(Fintype.card V)^2 := by
  let Z := (mix r x (rollup r x).val.1).val
  have p : ∀ h ∉ x.roots, SameBank (x.part h) Y Z :=
    fun h t => (w.old h).trans (mix_passive r x _ t)
  have g : ∀ h ∈ x.roots, UpdateBound m x Y Z h := by
    intro h t a b u
    obtain ⟨P,M,l,f,B,c,v,i⟩ := w.valid h t
    obtain ⟨c,d,e,r₁,r₂⟩ := deposit r t i v (u.same (w.old _)) (w.large _ t) (w.next _ t)
    exact ⟨c,d,e.same (mix_active r x _ t),r₁,r₂⟩
  obtain ⟨c,d,e,i,j⟩ := account_update w.consistent z p g
  have := limited w.large n s
  have := sum_le x x.roots
  rw [renew_val]
  exact ⟨c,d,e,by omega,by omega⟩
end
end FastLDMI.Tier.Inventory
