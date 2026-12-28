import GMP.Panels.Diary

/-!
# Costed correctness of the selected-slot loop
-/

namespace GMP.Panels.Commit

open GMP.Cost GMP.Shell Colors Dispatch Stack

variable {S : Type} {n h i : ℕ} {q : Directory S}
  {u v : Front (Fin n)} {C : Catalog q n} {s : Desk S}
  {b c : Book} {r : Groups} {o : Owners n} {x : Fin n} {xs : List (Fin n)}
  {w : Policy} {a a' : Ledger} {X : Finset (Fin n)} {order : Order n}
  {buf : Buffer} {z : Positions (Fin n)}

theorem Queued.visits (ready : Queued buf i xs) (ok : Admitted b order r o a xs)
    (fit : Fits C u s) (loc : Located C b) (w : Policy) :
    Processed C o order u w a r b s xs buf (Commit.visits q xs.length i buf ((w,a),r,b,s))
      (paperwork b xs) := by
  induction xs generalizing a b s u i with
  | nil =>
    simp only [Processed,Commit.visits,List.length_nil,loopFrom,logs,exclusions,paperwork,true_and]
    exact ⟨rfl,⟨rfl,rfl⟩,u,fit,.refl _ _,by dsimp only; omega⟩
  | cons x xs ih =>
    let t := Commit.adopt q (((w,a),r,b,s),x.val)
    let a' := record a w (b.info x.val) x.val
    obtain ⟨sz,⟨eq,e⟩,v,good,h,pay⟩ := (ok x List.mem_cons_self).adopt fit loc w
    have point : t.1 = ((w,a'),r,t.1.2.2.1,t.1.2.2.2) := Prod.ext eq (Prod.ext e rfl)
    have recurse := ih ready.tail (ok.tail h sz) good (h.located loc)
    unfold Processed at recurse
    rw [h.logs,h.exclusions,h.paperwork] at recurse
    obtain ⟨same,size,steady,j,done,k,cost⟩ := recurse
    rw [List.length_cons,visits_step q _ _ ready.head]
    unfold t a' at point
    rw [point,Processed,logs,exclusions,paperwork]
    refine ⟨same,size.trans sz,steady,j,done,h.chain k,?_⟩
    dsimp only at cost ⊢
    omega

theorem Holds.commitSlots (ready : Holds buf z h)
    (ok : Admitted b order r o a (sequenceOf z h))
    (fit : Fits C u s) (loc : Located C b) (w : Policy) :
    Processed C o order u w a r b s (sequenceOf z h) buf
      (Commit.commitSlots q (h,buf,(w,a),r,b,s)) (paperwork b (sequenceOf z h)+4) := by
  have result := ready.queued.visits ok fit loc w
  rw [show (sequenceOf z h).length = 2*(h+1) by simp [sequenceOf]] at result
  obtain ⟨same,size,steady,v,good,k,pay⟩ := result
  rw [commitSlots_eq]
  refine ⟨same,size,steady,v,good,k,?_⟩
  dsimp only at pay ⊢
  omega

end GMP.Panels.Commit
