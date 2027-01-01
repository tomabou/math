import FastLDMI.Crane.Ready

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Heron
open Global.Finder Arms Polar Star Crane Pulse
noncomputable section
variable {U K : Type} [Fintype U] [DecidableEq U] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d e : Finset U} {l : List U}
variable {r : Fin l.length → U} {t : Plan S h l r} {y z : Fin l.length} {u v : Finset (V l)}
variable {M : List (V l)} {c : Crown S h l M} {b : V l}
attribute [local instance 2000] instBEqOfDecidableEq
variable {R : List (V l)} {D : Axis (V l)} {w₀ : Axis U} {n : ℕ}


variable {X Y : Type} {m : ℕ}

def first (L : List X) (p : X → Pulse Bool) (x : X) :=
  roll L (fun i => do let t ← p i; Pulse.join t i) x
    (fun a b => do
      let k ← Pulse.fst a
      test k (fun _ => Pulse.snd a) (fun _ => ref b))

theorem first_correct (L : List X) (p : X → Pulse Bool) (x : X) :
    (p (first L p x).val).val ∧ (first L p x).val ∈ L ∨
      (first L p x).val = x ∧ ∀ i ∈ L, ¬(p i).val := by
  induction L with
  | nil => exact .inr ⟨rfl,by simp⟩
  | cons i L ih =>
    unfold first at *
    rw [roll]
    simp only [bind_val,test_val,ref_val,Pulse.join,Pulse.fst,Pulse.snd]
    by_cases v : (p i).val
    · rw [if_pos v];exact .inl ⟨v,by simp⟩
    rw [if_neg v]
    rcases ih with ⟨d,k⟩|⟨d,k⟩
    · exact .inl ⟨d,List.mem_cons_of_mem _ k⟩
    exact .inr ⟨d,by rw [List.forall_mem_cons];exact ⟨v,k⟩⟩

theorem first_ok {L : List X} {p : X → Pulse Bool} {x : X}
    (e : ∃ i ∈ L, (p i).val) : (p (first L p x).val).val := by
  rcases first_correct L p x with a|a
  · exact a.1
  obtain ⟨b,m,v⟩ := e
  exact (a.2 _ m v).elim

theorem first_time (L : List X) {p : X → Pulse Bool} (x : X)
    (h : ∀ i, (p i).time ≤ n) :
    (first L p x).time ≤ 3 + L.length*(n+18) := by
  unfold first
  refine roll_le (n:=n+5) (m:=7) _ _ _ ?_ ?_
  · intro i;simp only [bind_time,Pulse.join];have := h i;omega
  intro a b;simp only [bind_time,test_time,Pulse.fst,Pulse.snd,ref_time]
  split <;> decide

def ghostTest (w₀ : Axis U) (S : Slots U) (h i : U) := do
  let u ← read S.hub i
  let b ← equal w₀ u h
  test b (fun _ => ref false) (fun _ => do
    let z ← read S.height i
    lt 1 z)

theorem ghost_iff : (ghostTest w₀ S h i).val ↔ ghost S h i := by
  simp [ghostTest,Pulse.read,equal,test_val,lt,ghost]

def roster (w₀ : Axis U) (S : Slots U) (h : U) :=
  Crag.selected w₀.indices (ghostTest w₀ S h)

theorem roster_ok (w₀ : Axis U) (S : Slots U) (h : U) :
    (roster w₀ S h).Ensures (Roster S h) (3+w₀.len*36) := by
  constructor
  · rw [roster,Crag.selected_val]
    exact ⟨w₀.nodup.filter _,fun i => by simp [w₀.contains,ghost_iff]⟩
  exact Crag.selected_le (b:=18) (fun i => by
    simp [ghostTest,Pulse.read,equal,test_time,lt];split <;> decide)

end
end FastLDMI.Heron
