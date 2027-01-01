import FastLDMI.Platter.Service
import FastLDMI.Global.Slate.Map

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small Pulse Redo
noncomputable section
set_option synthInstance.maxSize 1800
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L A : Matrix V V K} {x : Bed V K} {X : Store V K}
    {m : V → V} {h i j : V} {H D : Finset V}
    {Y Y₀ W : Badge.Info V K} {z : V → Spoke.Cell V K}
    {N M R γ b c t n f g w a₀ : ℕ} {ε : ℝ} {useTies : Bool}
    {e : Fin b → V} {idx : V → Fin b} {v : Axis V} {l : List V}
variable {y y' : State V K} {a : Record (Fin b) K}
variable {d : Plan ε V K}
    [DecidableEq K]

def collect (v : Axis V) (m : V → V) (h : V) := do
  let s ← Pulse.mask v fun i => do
    let j ← Pulse.read m i
    equal v j h
  Pulse.collect v s

theorem collect_ok (v : Axis V) (m : V → V) (h : V) :
    (collect v m h).Ensures (fun l => l.Nodup ∧ l.toFinset = part univ m h) (8+v.len*38) := by
  unfold collect
  apply Ensures.mono
  · apply Pulse.fixed (x:=part univ m h)
    · ext i
      simp [mask_val,Pulse.read,equal]
    · exact mask_le v (n:=7) fun _ => le_rfl
    exact Slate.collected _ _
  omega

def start (d : Plan ε V K) (π : V ≃ Fin d.axis.len) (mate : V → V)
    (X : Store V K) (z : V → Spoke.Cell V K) (h : V)
    (l : List V) (b : Fin l.length) (y : State V K) := do
  let e ← vector l
  let idx ← Slate.index d.axis (slots l.length) e b
  service d π mate X z h e idx y

def attempt (d : Plan ε V K) (π : V ≃ Fin d.axis.len) (mate : V → V)
    (X : Store V K) (z : V → Spoke.Cell V K) (h : V) (l : List V) (y : State V K) :=
  inspect l (fun _ => ref y)
    (fun i t => start d π mate X z h (i::t) ⟨0,Nat.succ_pos _⟩ y)

variable (s : Scene d M γ f t c g w P X L Y₀ z) (π : V ≃ Fin d.axis.len)
    (p : P.mate h ≠ h) (u : h ∈ sons univ X.m) (k : h ∉ d.high g X.m)
    (l₀ : h ∉ D) (r₀ : Kept P X L Y₀ γ (d.high g X.m) D y)
include s p u k l₀ r₀

theorem start_ok (j : Fin l.length) (m : l.Nodup) (q : l.toFinset = part univ X.m h) :
    (start d π P.mate X z h l j y).Ensures (Kept P X L Y₀ γ (d.high g X.m) (insert h D))
      (19+d.axis.len*5+l.length*34+cost d γ f t c w l.length) := by
  have e := Slate.span m q
  rw [members] at e
  have u' := (mem_sons.mp u).2
  have t := Slate.index_ok d.axis (slots l.length) e.inj j
  rw [slots_len] at t
  unfold start
  apply Ensures.mono
  · apply Pulse.fixed (vector_val _) (vector_time _).le
    apply t.then_do
    intro idx a
    have h' : l.get (idx h) = h := by
      obtain ⟨i,v⟩ := e.fill h ⟨trivial,u'⟩
      rw [← v,a i]
    have y : narrow d.ties d.N g l.length := by
      rw [← List.toFinset_card_of_nodup m,q]
      exact not_not.mp (fun z => k (mem_filter.mpr ⟨u,z⟩))
    exact service_ok s π p ⟨e,a,h',y⟩ l₀ r₀
  omega

theorem attempt_ok (m : l.Nodup) (q : l.toFinset = part univ X.m h) :
    (attempt d π P.mate X z h l y).Ensures (Kept P X L Y₀ γ (d.high g X.m) (insert h D))
      (23+d.axis.len*5+l.length*34+cost d γ f t c w l.length) := by
  cases l with
  | nil =>
    have := childAt u
    rw [← q,List.toFinset_nil] at this
    exact (notMem_empty _ this).elim
  | cons i l =>
    have a := start_ok (l:=i::l) s π p u k l₀ r₀ ⟨0,Nat.succ_pos _⟩ m q
    refine ⟨a.1,?_⟩
    unfold attempt inspect
    have := a.2
    dsimp only
    omega

end
end FastLDMI.Platter
