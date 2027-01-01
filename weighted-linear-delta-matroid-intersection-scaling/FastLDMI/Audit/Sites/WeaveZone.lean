import FastLDMI.Audit.Sites.CoatZone
import FastLDMI.Audit.Sites.Plant

/-!
Combining a local list of engines keeps the masked result local. The
compiler uses the active row only through its packed values. Replacing
stale contents leaves the board and therefore the complete underlying
comparison run unchanged.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ
variable [DecidableEq K] [Fintype V] {A : Label V K} {D : Finset V}
    {u : V → V} {o : Extended.Reply V K} {P : List (Label V K)}
    {N : List (Bundle V K)}

theorem WeaveRows.locality (q : WeaveRows B A D u N o m) (a : A.pivot ∈ A.rows)
    (p : ReadsEach A.site.zone (Loom.flat (blocks N))) :
    (o.pivot ∈ A.site.zone ∧ Reads A.site.zone o.api) ∧
      ∀ g, AgreeRows A.rows A.normal g → WeaveRows B (A.withRow g) D u N o m := by
  cases q with
  | @run t n F c J b k r e h y w x v =>
    have i : ReadsEach A.site.zone t.result.1 := by rw [e,stage_exact]; exact p
    have z := i.joined (TF.standardOrder n) F.result.1 J
    subst r
    refine ⟨reply_here a z D u b,fun g f => .run e h ?_ w x (local_finish f D u _ b)⟩
    exact y.trans (i.front (fun i z => f i (List.mem_toFinset.mp z)) n B A.pivot)

theorem SplitRows.frame (q : SplitRows h B k A.rows D P m)
    (c : Fintype.card V ≤ 2^k) (r : Ready d A.rows) (p : Input h B A.site D u) :
    ∀ X ∈ P, Ready d X.rows ∧ Input h B X.site D u ∧ X.site.zone ⊆ A.site.zone := by
  obtain ⟨v,w⟩ := q.exact r
  obtain ⟨L,n,y,t,f,_⟩ := Seed.split d p.clean p.sparse ((card_le_univ _).trans c)
  obtain ⟨rfl,rfl⟩ := v.same y
  intro X e
  have a : X.site ∈ Sites.project P := List.mem_map_of_mem e
  exact ⟨w _ e,(f _ a).input,(t.march.member a).2.1⟩

theorem base_here (a : A.pivot ∈ A.rows) (D : Finset V) (u : V → V) :
    let o := (baseRows A.rows A.site D u).result
    o.pivot ∈ A.site.zone ∧ Reads A.site.zone o.api := by
  have p : A.site.pivot ∈ A.site.zone := List.mem_toFinset.mpr a
  have i : other A.rows A.pivot ∈ A.site.zone := List.mem_toFinset.mpr (other_mem a)
  exact reply_here a (reads_leaf p i) D u (Tree.singleton D u A.site _)

end FastLDMI.Audit.Sites
