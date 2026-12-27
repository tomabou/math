import GeneralMatching.Peeling.Trail

/-! 閉路の走査。毎回未使用辺を一つ消す。二本の平行辺も偶閉路になる。 -/
namespace GM.Peel
open Finset
noncomputable section

variable {g : Ends} {V E S T R U A B H I W : Nodes} {i j a b u v e n k : ℕ}
  {l : Ports} {q : List Ports}
open WM
open WM.Near.Peel (Rows blank flag change read write no_mark)

abbrev Trace := ℕ × ℕ × Bool × Ports
abbrev State := Board × List Ports × Option Trace
abbrev Progress := Option State

def beginRing (n : ℕ) (s : Board) (q : List Ports) (p : Item) : Progress :=
  some (edit false n s p,q,some (p.2.1,p.2.2,false,[(p.2.2,p.1)]))

def attach (n : ℕ) (s : Board) (q : List Ports) (t : Trace) (p : Item) : Progress :=
  let v := other p t.2.1
  let w := edit false n s p
  let l := (v,p.1)::t.2.2.2
  if decide (v=t.1) then
    if t.2.2.1 then some (w,l::q,none) else none
  else some (w,q,some (t.1,v,!t.2.2.1,l))

def follow (n : ℕ) (s : Board) (q : List Ports) (t : Trace) :=
  attach n s q t (entry n s (read n s.1 t.2.1).2)

def move (n : ℕ) (z : State) : Progress :=
  z.2.2.elim ((Trie.summary z.1.2).elim (some z) (fun p => beginRing n z.1 z.2.1 p))
    (fun t => follow n z.1 z.2.1 t)

def tick (n : ℕ) (z : Progress) : Progress := z.elim none (move n)

def walk (n : ℕ) (s : Board) (w : List Item) : Progress :=
  w.foldl (fun z _ => tick n z) (some (s,[],none))

def parity (l : Ports) := decide (l.length % 2 = 0)

theorem parity_cons (v e : ℕ) (l : Ports) : parity ((v,e)::l) = !parity l := by
  apply Bool.eq_iff_iff.mpr
  simp [parity]; omega

structure Rings (g : Ends) (E R : Nodes) (q : List Ports) : Prop where
  done : ∃ U, E = U ∪ R ∧ Packing g U q ∧ Disjoint (seen g U) (seen g R)

theorem Rings.initial (g : Ends) (E : Nodes) : Rings g E E [] :=
  ⟨∅,by simp,.nil,by simp [seen]⟩

theorem Rings.last (h : Rings g E ∅ q) : Packing g E q := by
  obtain ⟨U,eq,p,_⟩ := h.done
  rw [eq,union_empty]; exact p

theorem Rings.sub (h : Rings g E R q) : R ⊆ E := by
  obtain ⟨U,eq,_⟩ := h.done
  rw [eq]; exact subset_union_right

theorem Rings.close (h : Rings g E R q) (ring : Ring g.joins (pathV l) l)
    (eq : pathE l ∪ H = R) (dis : Disjoint (pathV l) (seen g H)) :
    Rings g E H (l::q) := by
  obtain ⟨U,hE,p,sep⟩ := h.done
  rw [←eq,seen_union,ring_seen ring,disjoint_union_right] at sep
  refine ⟨pathE l ∪ U,?_,.cons ring sep.1.symm p,?_⟩
  · rw [hE,←eq,union_comm (pathE l) U,union_assoc]
  · rw [seen_union,ring_seen ring,disjoint_union_left]
    exact ⟨dis,sep.2⟩

inductive Check (g : Ends) (n : ℕ) (E : Nodes) : Nodes → Progress → Prop
  | failed (bad : ¬Independent g E) : Check g n E ∅ none
  | ready {R s q} (table : Stored g n R s) (reg : Regular g R)
      (p : Rings g E R q) : Check g n E R (some (s,q,none))
  | busy {R H s q i j l} (table : Stored g n H s)
      (p : Rings g E R q) (t : Trail g R H i j l) :
      Check g n E H (some (s,q,some (i,j,parity l,l)))

variable {s : Board} {z : Progress}

theorem open_case (table : Stored g n R s) (reg : Regular g R)
    (p : Rings g E R q) :
    ∃ H, Check g n E H (tick n (some (s,q,none))) ∧ H.card ≤ R.card-1 := by
  simp only [tick,Option.elim,move]
  cases he : Trie.summary s.2 with
  | none =>
    have v := table.empty he
    subst R
    exact ⟨_,.ready table reg p,by simp⟩
  | some edge =>
    obtain ⟨e,hm,rfl⟩ := table.any he
    have t := trail_start reg hm (show g.joins (g.a e) e (g.b e) from .inl ⟨rfl,rfl⟩)
      (table.clean _ hm)
    exact ⟨_,.busy (table.remove hm) p t,by rw [card_erase_of_mem hm]⟩

theorem next_case (table : Stored g n H s) (p : Rings g E R q) (t : Trail g R H i j l) :
    ∃ W, Check g n E W (tick n (some (s,q,some (i,j,parity l,l)))) ∧ W.card ≤ H.card-1 := by
  obtain ⟨e,he,atj,eq,_⟩ := degree_one t.back
  obtain ⟨v,hv⟩ := atj.exists
  have sm := table.vertices _ (mem_seen.mpr ⟨_,he,atj⟩)
  have ne := open_edge table.clean he hv
  simp only [tick,Option.elim,move,follow,table.data _ sm,eq,table.get he,attach,other_eq hv,
    decide_eq_true_eq]
  by_cases hn : v = i
  · subst v
    rw [if_pos rfl]
    obtain ⟨reg,sep,out⟩ := t.finish he hv
    by_cases ev : l.length % 2 = 0
    · rw [if_pos ev] at out
      rw [if_pos (show parity l from decide_eq_true ev)]
      exact ⟨_,.ready (table.remove he) reg (p.close out (t.partition he _) sep),
        by rw [card_erase_of_mem he]⟩
    · rw [if_neg ev] at out
      rw [if_neg (show ¬ parity l from fun h => ev (of_decide_eq_true h))]
      exact ⟨_,.failed (fun h => out (h.sub p.sub)),by simp⟩
  · rw [if_neg hn,←parity_cons v e l]
    exact ⟨_,.busy (table.remove he) p (t.advance he hv ne hn),by rw [card_erase_of_mem he]⟩

theorem Check.next (h : Check g n E H z) :
    ∃ W, Check g n E W (tick n z) ∧ W.card ≤ H.card-1 := by
  cases h with
  | failed b => exact ⟨_,.failed b,by simp⟩
  | ready a b c => exact open_case a b c
  | busy a b c => exact next_case a b c

def outcome (z : Progress) : Option (List Ports) := z.elim none (fun p => some p.2.1)

def Checked (g : Ends) (E : Nodes) (z : Option (List Ports)) : Prop :=
  z.elim (¬Independent g E) (Packing g E)

theorem Check.last (h : Check g n E ∅ z) : Checked g E (outcome z) := by
  cases h with
  | failed b => exact b
  | ready _ _ p => exact p.last
  | busy _ _ t => have eq := t.front; simp [deg,incident] at eq

theorem run (table : Stored g n E s) (reg : Regular g E)
    (w : List Item) (big : E.card ≤ w.length) : Checked g E (outcome (walk n s w)) := by
  suffices ∀ z H, Check g n E H z → H.card ≤ w.length →
      Checked g E (outcome (w.foldl (fun z _ => tick n z) z)) from
    this _ _ (.ready table reg (Rings.initial ..)) big
  clear big
  induction w with
  | nil =>
    intro z H h hc
    rw [show H = ∅ from card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)] at h
    exact h.last
  | cons p w ih =>
    intro z H h hc
    obtain ⟨W,hw,le⟩ := h.next
    exact ih _ _ hw (by rw [List.length_cons] at hc; omega)

end
end GM.Peel
