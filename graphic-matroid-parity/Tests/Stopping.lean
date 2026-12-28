import GMP.Shortcut.Full

/-!
# A simple graph on which both greedy orders are suboptimal

The first and last labels each prevent every other choice. The two
middle labels form the path 2,0,1,3,4. A short list of circuits forces
the optimum. The argument does not evaluate a general continuation.
-/

namespace GMP.Stopping

open Finset Instance

def data : Array ℕ := #[0,4,1,4, 0,1,0,2, 1,3,3,4, 1,2,2,4]
def G := Endpoints.graph (by decide : Endpoints.Valid 5 4 data)
def win : Finset (Fin 4) := {1,2}
def answer : Array Bool := #[false,true,true,false]

abbrev Position := Fin 4 × Bool

private def order (e : Position) : ℕ :=
  if e.1 = 1 then (if e.2 then 0 else 1) else (if e.2 then 3 else 2)

private def tip (e : Position) : Fin 5 :=
  if e.1 = 1 then (if e.2 then 2 else 0) else (if e.2 then 3 else 1)

theorem feasible : G.Feasible win := by
  have leaf : ∀ e f : Position, e.1 ∈ win → f.1 ∈ win → order e ≤ order f →
      G.endsAt f (tip e) = if f = e then 1 else 0 := by decide
  intro S sub ne
  obtain ⟨e,mem,least⟩ := exists_min_image S order ne
  refine ⟨tip e,?_⟩
  have eq (f) (hf : f ∈ S) := leaf e f (mem_positions.mp (sub mem))
    (mem_positions.mp (sub hf)) (least f hf)
  rw [degree,sum_congr rfl eq]
  simp [mem]

/-- Four triangles and one four-cycle, one witness for each
two-label choice other than the middle pair. -/
private def obstruction : Fin 5 → Finset Position
  | 0 => {(0,false),(0,true),(1,false)}
  | 1 => {(0,true),(2,false),(2,true)}
  | 2 => {(0,true),(3,false),(3,true)}
  | 3 => {(1,false),(1,true),(3,false)}
  | _ => {(2,false),(2,true),(3,false),(3,true)}

theorem forced {T : Finset (Fin 4)} (good : G.Maximum T) : T = win := by
  have covers : ∀ S : Finset (Fin 4), win.card ≤ S.card → S ≠ win →
      ∃ i, obstruction i ⊆ positions S := by decide
  have bad : ∀ i, (obstruction i).Nonempty ∧ ∀ v, G.degree (obstruction i) v ≠ 1 := by decide
  by_contra other
  obtain ⟨i,sub⟩ := covers T (good.2 win feasible) other
  obtain ⟨v,vone⟩ := good.1 (obstruction i) sub (bad i).1
  exact (bad i).2 v vone

theorem readback {a : Array Bool} (size : a.size = 4) (best : G.Maximum (decode 4 a)) :
    a = answer := by
  have eq : mask (decode 4 a) = a := by
    refine Array.ext (by simp [size]) ?_
    intro i _ hi
    simp [mask,Array.getElem?_eq_getElem hi]
  rw [← eq,forced best]
  decide

open Execution

private theorem projected (r : Shortcut.Readout) (es : List Event)
    (h : r.total = (.inl answer,es)) : r.answer = .inl answer :=
  congrArg Prod.fst h

/-- The obligatory answer and the complete observation are
independent of which code is placed after the four tests. -/
theorem execution {L : ℕ} (h : 4 ≤ L) :
    let fs := Shortcut.tests L
    let x : Input := (5,data)
    (Shortcut.inspect fs x).answer = .inl answer ∧
      ∀ p : GraphicCode, (Shortcut.compile fs p).Executes x
        (answer,(Shortcut.inspect fs x).parts.flatten) := by
  have known := Shortcut.small L G h
  have eq : encode G = (5,data) := Endpoints.roundtrip _
  rw [eq,← Shortcut.inspect_spec] at known
  obtain ⟨⟨a,es⟩,found,size,best,_⟩ := known
  change a.size = 4 at size
  have ans : a = answer := readback size best
  subst a
  have hit : (Shortcut.inspect (Shortcut.tests L) (5,data)).answer = .inl answer :=
    projected _ es found
  exact ⟨hit,Shortcut.inspect_hit hit⟩

#print axioms execution

private def tally (es : List Event) : List ℕ :=
  ([.arithmetic,.compare,.field,.zeroTest,.logic,.load,.store,.assign,.guard] :
    List Event).map (fun e => es.count e)

private def run (L : ℕ) (x : Input) (goal : Shortcut.Outcome) (counts : List ℕ)
    (total : ℕ) (profile : List ℕ := []) : Bool :=
  let a := Shortcut.inspect (Shortcut.tests L) x
  let z := Shortcut.probe (Shortcut.tests L) x
  let same := match a.answer,goal with
    | .inl u,.inl v => u == v
    | .inr u,.inr v => u == v
    | _,_ => false
  same && a.parts.map List.length == counts && a.parts.flatten == z.2 &&
    z.2.length == total && (profile.isEmpty || tally z.2 == profile)

#guard run 8 (5,data) (.inl answer) [540,833,803,5511] 7687
  [1016,606,0,0,149,964,465,2950,1537]
#guard run 3 (5,data) (.inr (5,data)) [540,833,803,21] 2197
  [226,194,0,0,53,323,76,937,388]

private def three : Input := (15,data ++ data.map (·+5) ++ data.map (·+10))

#guard run 8 three (.inr three) [1558,2463,2373,45] 6439

end GMP.Stopping
