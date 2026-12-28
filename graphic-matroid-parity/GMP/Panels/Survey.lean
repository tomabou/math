import GMP.Panels.Votes

/-!
# Surveying a pivot using a global position

Direct elements take a single registry read. For shell elements,
the sibling directory supplies the exact bounds of the survey.
-/

namespace GMP.Panels.Commit

open GMP.Cost GMP.Shell Colors Finset

abbrev Survey := Book × Store

def survey (z : Survey × ℕ) : Run (Survey × Sample) :=
  let x := z.2
  Cost.bind (Cost.read z.1.1.1.1 x Meta.blank) fun m =>
  branch (Cost.lt m.kind 3)
    (fun _ =>
      Cost.bind (Cost.read z.1.2.1 x (false,0,0)) fun a =>
      Cost.bind (includeRow (blank,x,a.1,a.2.1)) fun s =>
      ret (z.1,s))
    (fun _ =>
      Cost.bind (Cost.read z.1.1.1.2 m.zeroId 0) fun start =>
      Cost.bind (Cost.add m.zeroId 1) fun next =>
      Cost.bind (Cost.read z.1.1.1.2 next 0) fun stop =>
      Cost.bind (Cost.sub stop start) fun len =>
      Cost.bind (Cost.mod x 2) fun shift =>
      let p := ballot (len,z.1,start,shift)
      ((p.1.1.1,p.1.2),p.2))

theorem survey_checked : Checked Bit survey := by
  certify_cost [includeRow_expr,ballot_checked]

variable {n : ℕ} {u : Front (Fin n)} {b : Book} {s : Store} {x : Fin n}
  {xs : List (Fin n)}

def family (b : Book) (x : Fin n) (xs : List (Fin n)) : Finset (Fin n) :=
  if (b.info x.val).kind < 3 then {x} else (permitted b.2 xs).toFinset

def fee (b : Book) (x : Fin n) := 20*b.sizeOfList x.val + 15

theorem survey_direct (rep : Rep u s) (ok : b.simple x.val) :
    let t := includeRow (blank,x.val,u.keep x,(u.tint x).val)
    survey ((b,s),x.val) = (((b,s),t.1),t.2+7) := by
  obtain ⟨_,row⟩ := rep.find x
  change (b.1.1[x.val]?.getD Meta.blank).kind < 3 at ok
  simp only [survey,Cost.read,Cost.lt,Cost.bind,ok,branch,decide_true,ite_true,row,
    Option.getD_some,ret,Prod.mk.injEq,true_and]
  omega

theorem survey_shell (shell : ¬ b.simple x.val) (s : Store) :
    let t := votes s b (b.first x.val) (x.val%2) 0 (b.count x.val) blank
    survey ((b,s),x.val) = ((t.1.1.1,t.1.2),t.2+14) := by
  change ¬ (b.1.1[x.val]?.getD Meta.blank).kind < 3 at shell
  simp only [survey,Cost.bind,Cost.read,Cost.lt,Cost.add,Cost.sub,Cost.mod,shell,branch,
    decide_false,Bool.false_eq_true,ite_false]
  simp only [ballot,bounded,Cost.loop,votes,Book.count,Book.first,Book.key,Book.info,
    Meta.readAt,Prod.mk.injEq,true_and]
  omega

theorem survey_spec (rep : Rep u s) (listed : ¬ b.simple x.val → b.Lists x xs) :
    let t := survey ((b,s),x.val)
    t.1.1 = (b,s) ∧ Poll u (family b x xs) t.1.2 ∧ t.2 ≤ fee b x := by
  dsimp only
  by_cases small : b.simple x.val
  · rw [survey_direct rep small]
    unfold Book.simple at small
    simp only [family,small,ite_true,fee,Book.sizeOfList,true_and]
    refine ⟨?_,?_⟩
    · simpa using (Poll.start u).includeRow x
    · have e := includeRow_le (blank,x.val,u.keep x,(u.tint x).val)
      omega
  obtain ⟨num,data⟩ := listed small
  rw [survey_shell small]
  unfold Book.simple at small
  obtain ⟨fixed,good,cost⟩ := votes_spec rep data (Poll.start u)
  simp only [family,small,ite_false,fee,Book.sizeOfList,num]
  rw [Finset.empty_union] at good
  exact ⟨congrArg Prod.fst fixed,good,by omega⟩

end GMP.Panels.Commit
