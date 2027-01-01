import FastLDMI.Audit.Sites.Line
import FastLDMI.Audit.Sites.Mesh

/-!
Entry and exit of the small flat routine. The globally ordered row list
is the supplied axis. Each line constructor receives the row pointer
from one specific `PourRows` output.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open TS2.Flat
variable [Fintype V] [DecidableEq K] {P : List (Label V K)}
    {xs : List V} {R : List (List V)}

inductive FlatRows (xs : List V) (h : V → V) (B : Matrix V V K) (k : ℕ) (f : V → K) :
    List (List V) → ℕ → Prop
  | run {P u j L t} : PourRows h B xs f P u j →
      LineRows h B k P L t →
      FlatRows xs h B k f (flatten L).val (1+j+1+(t+1+(flatten L).time))

theorem flat_link (b : Clean h B univ) (q : PourRows h B d.indices f P xs j) :
    (∀ A ∈ P, InFrame d h B A) ∧
    (pour d h B f).val = project P ∧ (pour d h B f).time = 1+j := by
  obtain ⟨p,z,_⟩ := q.exact (whole d)
  refine ⟨?_,Pulse.call_run (p:=survey d h B) (x:=f) (survey_single d h B) [] ⟨_,p⟩⟩
  intro A a
  have e := (p.correct b).1.flow.march
  have m : A.site ∈ project P := List.mem_map_of_mem a
  exact ⟨z A a,e.clean_site b m,(e.member m).1⟩

theorem flat_iff (b : Clean h B univ) (e : Fintype.card V ≤ 2^k) :
    FlatRows d.indices h B k f R m ↔
    (assemble d h B k f).val = R ∧ (assemble d h B k f).time = m := by
  constructor
  · intro z
    cases z with
    | run q r =>
      obtain ⟨a,v,t⟩ := flat_link b q
      obtain ⟨x,y⟩ := line_drop e a r
      simp only [assemble,Pulse.bind_val,Pulse.bind_time,v,t,x,y,and_self]
  rintro ⟨rfl,rfl⟩
  obtain ⟨P,u,j,p⟩ := Coordinates.poured d f b
  obtain ⟨Q,q,rfl⟩ := pour_pad p
  rw [← whole] at q
  obtain ⟨a,v,t⟩ := flat_link b q
  simp only [assemble,Pulse.bind_val,Pulse.bind_time,v,t]
  exact .run q (line_pad e a)

end FastLDMI.Audit.Sites
