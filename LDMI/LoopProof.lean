import LDMI.Storage

/-! Determinism, totality and resource bounds for the two loop rules. -/
namespace LDMI.Finished
variable {K W B I : Type} {T M U N : ℕ}

section
variable {R : I → Execution B → Prop} {v : I → B} (c : ∀ i, Finished (R i) (v i) T M)

/-- Only proof observations are accumulated here. The returned array is
specified separately by the values written to all its cells. -/
def writeLog (l : List I) : Execution Unit :=
  (l.map (fun i => (c i).out)).foldr Execution.write (.stop ())

theorem writes_iff (l : List I) (a : I → B) (r : Execution Unit) :
    Writes R a l r ↔ (∀ i ∈ l, a i = (c i).out.value) ∧ r = writeLog c l := by
  induction l generalizing r with
  | nil => simp [Writes,writeLog]
  | cons i l ih =>
    simp [Writes, (c i).exact_run, ih, writeLog, and_assoc]

theorem writes_bounds (l : List I) :
    (writeLog c l).trace.length ≤ 1 + l.length * (T+4) ∧
    (writeLog c l).peak ≤ l.length * (M+1) := by
  induction l with
  | nil => simp [writeLog,Execution.stop]
  | cons i l ih =>
    have := (c i).time
    have := (c i).space
    simp only [writeLog,List.map_cons,List.foldr_cons,Execution.write,List.length_append,
      List.length_cons,List.length_nil,Nat.succ_mul] at ih ⊢
    omega

def table {d : Axis I} (k : LoopBound d) :
    Finished (fun r => ∃ a t, Writes R a k.indices t ∧ r = Execution.tab k a t)
      v (11 + d.len * (T+4)) (3 + d.len * (M+1)) := by
  refine ⟨materialize k (fun i => (c i).out) Execution.value
    (fun a l => .tab k a (l.foldr Execution.write (.stop ()))),?_,?_,?_,?_⟩
  all_goals rw [materialize_eq]
  · intro r
    rw [k.full]
    constructor
    · rintro ⟨a,t,w,rfl⟩
      obtain ⟨h,rfl⟩ := (writes_iff c _ _ _).mp w
      rw [show a = (fun i => (c i).out.value) from funext (fun i => h i (d.contains i))]
      rfl
    · rintro rfl
      exact ⟨_,_,(writes_iff c _ _ _).mpr ⟨fun _ _ => rfl,rfl⟩,rfl⟩
  · exact funext (fun i => (c i).correct)
  · have h := (writes_bounds c d.indices).1
    unfold writeLog at h
    simp only [Execution.tab,List.length_append,k.time,List.length_cons,Axis.len]
    omega
  · exact Nat.add_le_add_left (writes_bounds c d.indices).2 3

end

section
variable {R : B → I → Execution B → Prop} {f : B → I → B}
  (c : ∀ b i, Finished (R b i) (f b i) T M)

def visit (l : List I) (b : B) :
    Finished (Visits R l b) (l.foldl f b) (1 + l.length * (T+3)) M := by
  induction l generalizing b with
  | nil =>
    refine ⟨.stop b,fun _ => by rw [Visits],rfl,?_,Nat.zero_le _⟩
    simp [Execution.stop]
  | cons i l ih =>
    let u := c b i
    let v := ih u.out.value
    refine ⟨.next u.out v.out,?_,?_,?_,?_⟩
    · intro r
      simp only [Visits,u.exact_run]
      simp [v.exact_run]
    · exact v.correct.trans (congrArg (fun z => l.foldl f z) u.correct)
    · have := u.time
      have := v.time
      simp only [Execution.next,List.length_append,List.length_cons,List.length_nil,Nat.succ_mul]
      omega
    · exact max_le u.space v.space

def loop {S : Execution B → Prop} {b : B} (u : Finished S b U N) {d : Axis I} (k : LoopBound d) (s : Layout K W B) :
    Finished (fun r => ∃ a v, S a ∧ Visits R k.indices a.value v ∧ r = Execution.scan k s a v)
      (d.indices.foldl f b) (U + 11 + d.len * (T+3)) (N + 5 + 2 * s.words + M) := by
  let v := visit c d.indices u.out.value
  refine ⟨.scan k s u.out v.out,?_,?_,?_,?_⟩
  · intro r
    simp only [u.exact_run,k.full]
    simp [v.exact_run]
  · exact v.correct.trans (congrArg (fun z => d.indices.foldl f z) u.correct)
  · have := u.time
    have := v.time
    simp only [Execution.scan,List.length_append,k.time,List.length_cons,Axis.len]
    omega
  · have := u.space
    have := v.space
    simp only [Execution.scan,k.peak]
    omega

end
end LDMI.Finished
