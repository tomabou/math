import GMP.Tree.Encoded

/-!
# One checked traversal instruction

Every iteration is a fixed number of scalar operations, even when an
already seen endpoint is skipped. Unused iterations after termination
only test the stack sentinel and the remaining-candidate counter.
-/

namespace GMP.Tree

open Finset GMP.Cost GMP.Reduction.ArrayCode

variable {n m : ℕ} {a : Trail n m} {z : Machine} {G : Instance (Fin n) (Fin m)}
  {S : Finset (Edge m)} {e : Edge m} {u v : Fin n} {l : List (Fin n)}
  {r : Entries n m}

theorem Trail.Valid.stopped (h : Trail.Valid G S a) (zero : a.left = 0)
    (nil : a.w.t.stack = []) : a.weight = 0 := by
  have done := Trail.finished h zero nil
  have all : a.w.t.seen = univ := eq_univ_of_forall (fun x => (done x).1)
  have empty : a.q = Inbox.empty n m := funext fun x => h.inbox.done _ (done x)
  simp [Trail.weight,zero,all,nil,empty]

namespace Machine

def StepOK (G : Instance (Fin n) (Fin m)) (S : Finset (Edge m)) (a : Trail n m)
    (z : Machine) :=
  ∃ b, Trail.Valid G S b ∧ Encoded b z ∧ b.weight ≤ a.weight-1

theorem candidate_spec (h : Trail.Valid G S a) (p : Encoded a z) (nil : a.w.t.stack = []) :
    StepOK G S a (candidate n (2*m) z).1 ∧ (candidate n (2*m) z).2 ≤ 17 := by
  by_cases zero : a.left = 0
  · have eq : candidate n (2*m) z = (z,2) := by
      simp [candidate,p.left,zero,branch,Cost.eq,ret]
    rw [eq]
    exact ⟨⟨a,h,p,by rw [h.stopped zero nil]⟩,by simp⟩
  have bound := h.left
  let v : Fin n := ⟨a.left-1,by omega⟩
  have pos : a.left = v.val+1 := by simp only [v]; omega
  have idx : z.left-1 = v.val := by rw [p.left]
  have name : 2*m+z.left = rootId m v := by rw [p.left]; unfold rootId; omega
  have ne : z.left ≠ 0 := p.left ▸ zero
  by_cases new : v ∉ a.w.t.seen
  · obtain ⟨ok,wt⟩ := h.start pos nil new
    have eq : candidate n (2*m) z = ((enter (z.left-1) v.val (rootId m v) z).1,14) := by
      simp only [candidate,branch,Cost.eq,ne,decide_false,Bool.false_eq_true,ite_false,
        Cost.bind,Cost.sub,idx,p.test h.sound.ord v,decide_eq_true new,ite_true,Cost.add,name,
        enter_eq]
    rw [eq]
    exact ⟨⟨a.start v,ok,p.start h.sound.ord new,by omega⟩,by simp⟩
  obtain ⟨ok,wt⟩ := h.skip pos (not_not.mp new)
  have eq : candidate n (2*m) z = (((z.left-1,z.top,z.count),z.2),8) := by
    simp only [candidate,branch,Cost.eq,ne,decide_false,Bool.false_eq_true,ite_false,
      Cost.bind,Cost.sub,idx,p.test h.sound.ord v,decide_eq_false new,ret]
  rw [eq]
  exact ⟨⟨a.skip,ok,p.skip,by omega⟩,by simp⟩

theorem inspect_nil (h : Trail.Valid G S a) (p : Encoded a z) (head : a.w.t.stack = u::l)
    (nil : a.q u = []) :
    StepOK G S a (inspect n z).1 ∧ (inspect n z).2 ≤ 17 := by
  have chain := p.lists.chain u
  rw [nil] at chain
  have readHead : Cost.read z.links.2 z.top 0 = (0,1) := by
    rw [p.active head]
    exact Prod.ext chain.zero rfl
  have eq : inspect n z = ((close n z).1,8) := by
    rw [inspect,readHead]
    rfl
  obtain ⟨ok,wt⟩ := h.pop head nil
  rw [eq]
  exact ⟨⟨a.pop u l,ok,p.pop h.sound head,by omega⟩,by simp⟩

theorem inspect_cons (h : Trail.Valid G S a) (p : Encoded a z) (head : a.w.t.stack = u::l)
    (top : a.q u = (v,e)::r) :
    StepOK G S a (inspect n z).1 ∧ (inspect n z).2 ≤ 17 := by
  have chain := p.lists.chain u
  rw [top] at chain
  obtain ⟨pos,j,cell,rest⟩ := chain.head
  let k := load z.links.2 u.val
  have readHead : Cost.read z.links.2 z.top 0 = (k,1) := by rw [p.active head]; rfl
  have readArc : Cost.read z.links.1 k (0,0,0) = ((v.val,inputId e,j),1) := by
    exact Prod.ext cell rfl
  have ne : k ≠ 0 := Nat.ne_of_gt pos
  let y := (advance j z).1
  have py : Encoded (a.discard u r) y := p.advance head rest
  have price : (advance j z).2 = 2 := rfl
  by_cases new : v ∉ a.w.t.seen
  · obtain ⟨ok,wt⟩ := h.follow head top new
    have eq : inspect n z = ((enter y.left v.val (inputId e) y).1,17) := by
      have test : fresh n y.nodes v.val = (true,3) := by
        rw [py.test h.sound.ord,Trail.discard,decide_eq_true new]
      have en : (enter y.left v.val (inputId e) y).2 = 4 := rfl
      simp only [inspect,readHead,Cost.bind,branch,Cost.eq,ne,decide_false,
        Bool.false_eq_true,ite_false,readArc,descend,price]
      simp only [y] at test en ⊢
      simp only [test,ite_true,en]
    rw [eq]
    exact ⟨⟨a.follow u v e r,ok,py.enterChild h.sound.ord new u e,by omega⟩,by simp⟩
  obtain ⟨ok,wt⟩ := h.discard head top (not_not.mp new)
  have eq : inspect n z = (y,13) := by
    have test : fresh n y.nodes v.val = (false,3) := by
      rw [py.test h.sound.ord,Trail.discard,decide_eq_false new]
    simp only [inspect,readHead,Cost.bind,branch,Cost.eq,ne,decide_false,
      Bool.false_eq_true,ite_false,readArc,descend,price]
    simp only [y] at test
    simp only [test,Bool.false_eq_true,ite_false,ret]
    rfl
  rw [eq]
  exact ⟨⟨a.discard u r,ok,py,by omega⟩,by simp⟩

theorem step_spec (h : Trail.Valid G S a) (p : Encoded a z) :
    StepOK G S a (step n (2*m) z).1 ∧ (step n (2*m) z).2 ≤ 19 := by
  cases head : a.w.t.stack with
  | nil =>
    have eq : step n (2*m) z = ((candidate n (2*m) z).1,1+(candidate n (2*m) z).2+1) := by
      have empty : z.top = n := by rw [p.top,head,tip_nil]
      simp only [step,branch,Cost.eq,empty,decide_true,ite_true]
    rw [eq]
    exact ⟨(candidate_spec h p head).1,by
      have := (candidate_spec h p head).2
      dsimp only
      omega⟩
  | cons u l =>
    have ne : z.top ≠ n := by rw [p.active head]; exact u.isLt.ne
    have eq : step n (2*m) z = ((inspect n z).1,1+(inspect n z).2+1) := by
      simp only [step,branch,Cost.eq,ne,decide_false,Bool.false_eq_true,ite_false]
    have ok : StepOK G S a (inspect n z).1 ∧ (inspect n z).2 ≤ 17 := by
      cases top : a.q u with
      | nil => exact inspect_nil h p head top
      | cons pair r =>
        rcases pair with ⟨v,e⟩
        exact inspect_cons h p head top
    rw [eq]
    exact ⟨ok.1,by have := ok.2; dsimp only; omega⟩

end Machine
end GMP.Tree
