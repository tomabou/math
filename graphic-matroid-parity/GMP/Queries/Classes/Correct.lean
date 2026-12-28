import GMP.Queries.Classes.Search

/-!
# Soundness, completeness and cost of the color loop
-/

namespace GMP.Queries.Classes

open GMP.Cost GMP.Structures.Mutations Keys.Index
open Anchor (Item)
open Keys (Bit)

variable {R S : Type} {p : Lookup R S} {b j k c : ℕ} {s : S} {a : Maybe R}
  {g : Table R} {v : Multiset (Row ℕ)} {z : Ban} {ρ : Bool} {f : R → Bit}

theorem Valid.inspect (q : Valid p b g v k z ρ f s c)
    (l : Located (portion b g v k z ρ f j) a) (atJ : j < 2*b) :
    let u := inspect p j ((request b k z,a),s)
    u.1.1.1 = request b k z ∧ u.1.2 = s ∧ Located (portion b g v k z ρ f (j+1)) u.1.1.2 ∧
    u.2 ≤ 27+4*b+c := by
  obtain ⟨id,yes,fee⟩ := test_spec b k j z
  by_cases h : accepts z j
  · obtain ⟨back,hit,cost⟩ := q _ atJ h
    obtain ⟨found,time⟩ := union l h hit
    simp only [Classes.inspect,Cost.bind,frame,branch,ret,yes.mpr h,id,ite_true,back,fee]
    exact ⟨True.intro,True.intro,found,by omega⟩
  · have e := Bool.eq_false_iff.mpr (fun x => h (yes.mp x))
    simp only [Classes.inspect,Cost.bind,branch,ret,e,Bool.false_eq_true,ite_false,fee]
    refine ⟨True.intro,True.intro,l.congr ?_,by omega⟩
    intro x
    constructor
    · rintro ⟨i,hi,r⟩
      exact ⟨i,by omega,r⟩
    · rintro ⟨i,hi,r⟩
      have ne : i ≠ j := fun eq => h (eq ▸ r.1)
      exact ⟨i,by omega,r⟩

theorem Valid.scan (q : Valid p b g v k z ρ f s c) (r : R) (atJ : j ≤ 2*b) :
    let u := loop j (Classes.inspect p) ((request b k z,(false,r)),s)
    u.1.1.1 = request b k z ∧ u.1.2 = s ∧ Located (portion b g v k z ρ f j) u.1.1.2 ∧
    u.2 ≤ 1+j*(29+4*b+c) := by
  induction j with
  | zero =>
    exact ⟨rfl,rfl,⟨by simp [loop,loopFrom],fun _ h =>
      by obtain ⟨_,hi,_⟩ := h; omega⟩,by simp [loop,loopFrom]⟩
  | succ j ih =>
    obtain ⟨a,e,old,cost⟩ := ih (by omega)
    let u := loop j (Classes.inspect p) ((request b k z,(false,r)),s)
    have eq : u.1 = ((request b k z,u.1.1.2),s) := Prod.ext (Prod.ext a rfl) e
    obtain ⟨t,w,l,y⟩ := q.inspect old atJ
    rw [loop_succ]
    change (Classes.inspect p j u.1).1.1.1 = _ ∧ (Classes.inspect p j u.1).1.2 = _ ∧
      Located _ (Classes.inspect p j u.1).1.1.2 ∧ u.2+(Classes.inspect p j u.1).2+2 ≤ _
    rw [eq,Nat.succ_mul j]
    exact ⟨t,w,l,by unfold u; omega⟩

def fee (b c : ℕ) := 1+2*b*(29+4*b+c)

theorem Valid.search (q : Valid p b g v k z ρ f s c) (pos : 0 < b/2)
    (small : ∀ x ∈ v, x.2 < 2^(b/2)) (ban : z.2 < 2^(b/2)) (r : R) :
    let u := Classes.search p r (s,request b k z)
    u.1.1 = s ∧ Located (Answers g v k z f) u.1.2 ∧ u.2 ≤ fee b c := by
  obtain ⟨_,out,ans,cost⟩ := q.scan r le_rfl
  exact ⟨out,ans.congr (fun i => (answers_iff ρ pos small ban i).symm),cost⟩

end GMP.Queries.Classes
