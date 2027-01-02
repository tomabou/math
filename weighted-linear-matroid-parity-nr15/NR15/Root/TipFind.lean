import NR15.Root.TipMark

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Loom
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {X D R V S T : Finset ℕ} {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {x y w : Sheet F} {J : Net.Plan} {L M H : Log F} {t : Tag F}
    {v : ℕ → I → F} {g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {C C' : Wires.Code F} {o : Wires.Gate F} {mem : Mem F}

variable {P P' : Cable} {s s' : Program F}

variable {line : ℕ → Bool × ℤ} {shade : I → Bool × ℤ} {tags : Mem (Tag F)}

variable {keep : Mem Bool} {e : Hint F} {logs : Mem (Index.Message F)}

variable {B : Pack F} {z₀ y₀ : Sheet F} {θ ψ : ℕ → F} {J₁ J₂ : Net.Plan}
  {k₀ : I} {v₀ : Index.Receipt}

abbrev Tip (F : Type) := ℕ × F
def pick (logs : Mem (Index.Message F)) (θ ψ : Mem F) (k : ℕ) (p : Tip F) :=
  let t := (logs k).1
  if route θ t = 0 then p else (k,route ψ t)
def locate (logs : Mem (Index.Message F)) (θ ψ : Mem F) (k : ℕ) :=
  scan (0,0) (fun i => pick logs θ ψ (k+i))

def Focus (logs : Mem (Index.Message F)) (k : ℕ) (M : Log F) :=
  ∀ i (m : i < M.length), (logs (k+i)).1 = M[i].1

theorem focus (e : Listed logs (L ++ (raises {i} M ++ H))) : Focus logs L.length M := by
  intro j m
  rw [e _ (by rw [List.length_append,List.length_append,length_raise];omega),
    List.getElem_append_right (Nat.le_add_right ..) ]
  simp only [Nat.add_sub_cancel_left]
  rw [
    List.getElem_append_left (by simpa using m)]
  simp [raises]

theorem segment {k : ℕ} (e : Focus logs k (L ++ M)) :
    Focus logs k L ∧ Focus logs (k+L.length) M := by
  constructor
  · intro i m
    rw [e _ (by simp;omega),List.getElem_append_left m]
  intro i m
  rw [add_assoc,e _ (by simpa),List.getElem_append_right (Nat.le_add_right ..)]
  simp only [Nat.add_sub_cancel_left]

theorem locate_one (a : Focus logs k (L ++ e :: M))
    (b : route θ e.1 ≠ 0) (c : Stops θ M) :
    locate logs θ ψ k (L ++ e :: M).length = (k+L.length,route ψ e.1) := by
  induction M using List.reverseRecOn with
  | nil =>
    rw [List.length_append,List.length_singleton,locate,scan,pick]
    have d := (segment a).2 0 (by simp)
    simp only [Nat.add_zero,List.getElem_cons_zero] at d
    rw [d,ite_eq_right b]
  | append_singleton M w ih =>
    rw [← List.cons_append,← List.append_assoc] at a ⊢
    have z := (segment a).2 0 (by simp)
    simp only [Nat.add_zero,List.getElem_cons_zero] at z
    rw [List.length_append,List.length_singleton]
    change pick logs θ ψ _ (locate logs θ ψ k _) = _
    rw [pick,z,ite_eq_left (c w (by simp)),ih (segment a).1
      (fun _ e => c _ (List.mem_append_left _ e))]

def measure (B : Pack F) (r : Index.Receipt) (j : ℕ) :=
  let b := r.1.1.1
  let n := r.1.2.1 - b
  locate (sheet B) (struck (nodes B) j b n) (struck (nodes B) r.2.1 b n)
    r.1.1.2 (r.1.2.2-r.1.1.2)

end NR15.Root.Loom
