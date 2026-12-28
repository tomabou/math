import GMP.Time.Search.Action

/-!
# End-to-end specification of preparation

The issued packet contains a concrete scalar plan and the array of
all incoming labels. Its charge is linear in the number of labels it
will actually install, including any retired name and any new tip.
-/

namespace GMP.Search.Change

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb

variable {n m k : ℕ} {x y g : Node n m} {t w : State (Node n m) Bit}
  {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m} {f : Fork (Node n m)}
  {p : Blend.Stamps} {q : Guide} {r : Found} {a : Workspace}

structure Issued (A : UMP.PairMatrix Bit n m) (s : UMP.Selection m) (t : State (Node n m) Bit)
    (k : ℕ) (x y : Node n m) (w : State (Node n m) Bit) (q : Guide) (p : Blend.Stamps)
    (u : Run Packet) : Prop where
  tables : u.1.2.1 = q ∧ u.1.2.2.2 = p
  reuse : u.1.2.2.1.Ready (Tree.capacity n m)
  action : ∃ xs live, Action A s t k x y w u.1.1.1 xs live ∧
    u.1.1.2 = Roll.encode ((config A s).height w) live xs ∧
    u.2 ≤ 116 + 108*xs.length

theorem issue_lower (ok : valid A s t) (h : Physical.Discovery (config A s) t k x y)
    (both : Bool) (ready : a.Ready (Tree.capacity n m)) (q : Guide) (p : Blend.Stamps) :
    Issued A s t k x y ((config A s).discover t k x y both) q p
      (prepareLower ((call t k x y,num ((config A s).mate y),both),q,a,p)) := by
  let src : Change.Sources := (q,a,p)
  let v := num ((config A s).mate y)
  have e := prepareLower_val (call t k x y) v both src
  dsimp only [v] at e
  rw [lower_val (Change.ready ok) h both] at e
  constructor
  · rw [e]; exact ⟨rfl,rfl⟩
  · rw [e]; exact ready
  · rw [e]
    refine ⟨_,_,Action.discover h both,(Roll.Lower.create_actual h both).1,?_⟩
    exact (prepareLower_cost _ _ _ _).trans (by omega)

theorem issue_upper (ok : valid A s t) (scan : (config A s).MergeScan t k x y)
    (found : t.fork x y = some f) (loc : Located p t.vl) (h : q.Models t)
    (fresh : a.Ready (Tree.capacity n m)) :
    Issued A s t k x y ((config A s).merge t k x y) q p
      (prepareUpper (call t k x y,q,a,p)) := by
  obtain ⟨_,hist⟩ := ok.1.2.2.2
  have b := bank A s
  obtain ⟨r,proof,eq,cost⟩ :=
    prepareUpper_spec b scan found loc (roots_once A s) hist h fresh
  dsimp only at eq
  constructor
  · rw [eq]; exact ⟨rfl,rfl⟩
  · rw [eq]; exact proof.ready
  · rw [eq]
    by_cases same : f.left = f.right
    · obtain ⟨g,arm⟩ := (scan.found b found).2 same
      rw [arm.merge found,inserted b scan found arm (visible ok) loc proof]
      refine ⟨_,_,Action.insert scan found arm,?_,?_⟩
      · dsimp only [roll]
        rw [proof.keep]
        exact congrArg Prod.snd (Roll.Upper.inserted b scan found arm (visible ok) loc h)
      · simp only [List.length_append,List.length_singleton]
        omega
    rw [Config.reuse_eq same found,reused proof same]
    refine ⟨_,_,Action.reuse scan found same,?_,cost⟩
    dsimp only [roll]
    rw [proof.keep]
    exact congrArg Prod.snd (Roll.Upper.reused b scan found (visible ok) loc h)

end GMP.Search.Change
