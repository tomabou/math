import Rank2.Online.Base

/-! Translate an arbitrary address order to consecutive row numbers.
The inverse is used only by the reference semantics. -/
set_option autoImplicit false
namespace Rank2.Online.Ordinal
open Address
variable {I J : Type}

def drain (a : Array I) : List I → Run (Array I)
  | [] => .step a 4
  | i::t =>
    let r := drain (a.push i) t
    ⟨r.val,12+r.work,r.peak⟩

theorem drain_spec (a : Array I) (l : List I) :
    (drain a l).val.toList = a.toList ++ l ∧
    (drain a l).work = 12*l.length+4 ∧ (drain a l).peak = 0 := by
  induction l generalizing a with
  | nil => simp [drain,Run.step]
  | cons i t ih =>
    obtain ⟨hv,hw,hp⟩ := ih (a.push i)
    simp only [drain,hv,hw,hp,Array.toList_push,List.append_assoc,List.singleton_append,
      List.length_cons,true_and,and_true]
    omega

theorem drain_empty (l : List I) : (drain #[] l).val = l.toArray := by
  apply Array.toList_inj.mp
  simp only [(drain_spec _ _).1,List.nil_append]

structure Names (I : Type) [Address I] where
  n : ℕ
  labels : Vector I n
  lt : ∀ i j : Fin n, i < j → key (labels.get i) < key (labels.get j)
  all : Function.Surjective labels.get

variable [Address I]
namespace Names

def atPos (u : Names I) := u.labels.get

theorem inj (u : Names I) : Function.Injective u.atPos := by
  intro i j h
  rcases lt_trichotomy i j with e|e|e
  · exact ((u.lt i j e).ne (congrArg key h)).elim
  · exact e
  exact ((u.lt j i e).ne (congrArg key h.symm)).elim

noncomputable def eqv (u : Names I) : Fin u.n ≃ I :=
  Equiv.ofBijective u.atPos ⟨u.inj,u.all⟩

theorem count [Fintype I] (u : Names I) : u.n = Fintype.card I := by
  simpa using Fintype.card_congr u.eqv

def ofList (l : List I) (hs : Sorted l) (ha : ∀ i, i ∈ l) : Names I :=
  let a := (drain #[] l).val
  have he : a = l.toArray := drain_empty _
  let v : Vector I a.size := ⟨a,rfl⟩
  have hg : v.toList = l := by change a.toList = l;rw [he,List.toList_toArray]
  have h : ∀ i : Fin a.size, v.get i = l[i.val]'(by rw [← hg];simp) := by
    intro i
    simp [← hg,Vector.get]
  ⟨a.size,v,by
    intro i j hij
    rw [h,h]
    exact List.pairwise_iff_getElem.mp hs _ _ _ _ hij,by
    intro i
    obtain ⟨j,hj⟩ := List.get_of_mem (ha i)
    have hn : l.length = a.size := by rw [← hg];simp
    refine ⟨j.cast hn,?_⟩
    rw [h]
    exact hj⟩

noncomputable def fixed (I : Type) [Address I] [Fintype I] : Names I :=
  ofList (ordered Finset.univ) (pairwise_ordered _)
    (fun i => mem_ordered.mpr (Finset.mem_univ i))

def index (I : Type) [Address I] [Listing I] : Run (Names I) :=
  let r := Listing.make (I:=I) ()
  let a := drain #[] r.val
  ⟨ofList r.val Listing.sorted Listing.all,r.work + 2*a.work + 24,0⟩

theorem index_val (I : Type) [Address I] [Fintype I] [Listing I] :
    (index I).val = fixed I := by
  have e : ∀ (l t : List I) (hs : Sorted l) (ha : ∀ i, i ∈ l)
      (hs' : Sorted t) (ha' : ∀ i, i ∈ t), l=t → ofList l hs ha = ofList t hs' ha' := by
    intro _ _ _ _ _ _ h
    cases h
    rfl
  exact e _ _ Listing.sorted Listing.all (pairwise_ordered _)
    (fun i => mem_ordered.mpr (Finset.mem_univ i)) Listing.order

theorem index_work (I : Type) [Address I] [Fintype I] [Listing I] {N : ℕ}
    (h : Fintype.card I ≤ N) :
    (index I).work ≤ ((Listing.fee I + 1)*(Fintype.card I+1))*rate N := by
  have ht := (Listing.work (I:=I)).trans (listCost_rate (Listing.length.trans_le h))
  simp only [index, (drain_spec _ _).2.1]
  rw [← Listing.length,Nat.add_mul (Listing.fee I) 1,Nat.one_mul,Nat.add_mul _ _ (rate N)]
  have hu := Nat.mul_le_mul_left ((Listing.make (I:=I) ()).val.length+1) (rate_large N)
  omega

end Names
end Rank2.Online.Ordinal

