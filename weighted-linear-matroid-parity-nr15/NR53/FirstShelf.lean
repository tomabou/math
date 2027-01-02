import NR53.Bloom
import NR53.OpeningOrder
import NR53.ShelfCost

/-! Singleton roots are installed in their original order, with
an empty real projection and the root's own address. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI
open Finset UMP.HI UMP.HI.Reverse UMP.HI.Config UMP.Dictionary
variable {r p N j k : ℕ} {J : Selection p} {S : Selection r}
  {F : Type} [Field F] [DecidableEq F] {M : Three.Data J S F}
variable {a : Roster} {i : ℕ}

def emptyShelf : Shelves := (fun _ => Tape.nil,fun _ => (0,0),fun _ => blank)
def rootShelf (l : Ids) := saveAll emptyShelf l 0 (fun i => (i,Tape.nil))

theorem input_real {x : Vertex p r (N+1)} (h : x ∈ (cfg J S N).input) :
    ∃ i b, x = .inl (i,b) := by
  obtain ⟨j,_,m⟩ := List.mem_flatMap.mp h
  rcases List.mem_cons.mp m with e|m
  · exact ⟨j,false,e⟩
  · exact ⟨j,true,List.mem_singleton.mp m⟩

theorem root_unit {x : Vertex p r (N+1)} (h : x ∈ (cfg J S N).roots) :
    ∃ i ∈ S, x = .inr (.inl i) := by
  obtain ⟨i,m,e⟩ := List.mem_map.mp h
  exact ⟨i,of_decide_eq_true (List.mem_filter.mp m).2,e.symm⟩

theorem root_count (J : Selection p) (S : Selection r) (N : ℕ) :
    (cfg J S N).roots.length ≤ r := by
  simp only [cfg,UMP.HI.Reverse.setup,List.length_map]
  exact (List.length_filter_le _ _).trans_eq List.length_finRange

theorem root_unique (J : Selection p) (S : Selection r) (N : ℕ) :
    (cfg J S N).roots.Nodup := by
  apply List.Nodup.map
  · intro i j h
    exact Sum.inl.inj (Sum.inr.inj h)
  · exact (List.nodup_finRange r).filter _

theorem init_buckets {V : Type} (l : List V) :
    (VL.init []).push l (fun _ => 0) = VL.init l := by
  simp only [VL.init,VL.push]
  congr 1
  funext k
  by_cases e : k = 0
  · simp [e]
  · simp [e,Ne.symm e]

omit [Field F] [DecidableEq F] in
theorem root_housed (A : Vertex p r (N+1) → Vertex p r (N+1) → F) :
    Housed ident (cfg J S N) ((cfg J S N).start A)
      (rootShelf (Tape.raw ident (cfg J S N).roots)) := by
  let c := cfg J S N
  let f := fun x => strand ident c ((c.start A).path x)
  have empty : Contains ident (VL.init []) f emptyShelf := by
    constructor <;> simp [emptyShelf,VL.init]
  have good : ∀ x ∈ c.roots, (ident x,Tape.nil) = f x := by
    intro x m
    obtain ⟨i,hi,rfl⟩ := root_unit m
    simp only [f,strand,UMP.HI.Config.start,ite_eq_left m]
    simp [c,UMP.HI.Reverse.setup]
  have h := empty.many (h := fun _ => 0) (j := 0) (g := fun i => (i,Tape.nil))
    ident_inj (root_unique J S N) (by simp [VL.init]) good
    (by intro i m;rw [← good i m];simp [Tape.nil])
  simp only [accepted,drops,Nat.zero_ne_add_one,decide_false,Bool.not_false,
    List.filter_true,init_buckets] at h
  exact h

end NR53.Ordinary.HI
