import Rank2.UniformForest.Assemble

/-! Only rows in unresolved pair records are needed. The same physical
mask writer used for exterior columns handles duplicates and empty sets. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Screening

variable {B E : Support m} {A : Wire} {c : ℕ}
    {I : Type} [Fintype I] {f : I → Fin p} {r : Bank A (Line m) I}
    {a : Bank A (Line m) Unit} {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {x : Activation.Spots m p} {s : Pointers E p} {d : Road m}
    {G : Tree B} {z : Fin m}

variable {Y : Memory m p} {J : Journal Y} {P : Draft J} {H : Draft.Shape J}
    {D : Sheet m} {l : Bits m} {F : Scan.Frames m} {i : P.Nodes}

variable {y : Directory m} {U : Support m} {t : Bundle P}
open scoped Classical


def request : Tag m p → Option (StripTest m p)
  | .pair i j d => some ⟨i.1,j.1,.inl d,.inl d,false⟩
  | _ => none

def needs (t : Vector (Tag m p) m) : Run (Road m) :=
  pass (fill fun i => .step (request (t.get i)) 16) Exterior.road

theorem hit (a : Valid B p) (v : Fin m) :
    Exterior.Hit (request a.val) v ↔ (view a).failed = true ∧ (view a).needed v = true := by
  rcases a with ⟨a,ha⟩
  cases a <;>
    simp [Exterior.Hit,request,view,Challenge.failed,Challenge.needed,Internal.pairMask]

theorem touched (t : Bundle P) (v : Fin m) :
    (∃ j, Exterior.Hit (request (t.data.get j)) v) ↔
    Draft.scope (translate t) v = true := by
  rw [Draft.scope,areas_iff]
  constructor
  · rintro ⟨j,hj⟩
    have hm : j ∈ Set.range (index P) := by
      by_contra hn
      rw [t.idle j hn] at hj
      simp [request,Exterior.Hit] at hj
    obtain ⟨i,rfl⟩ := hm
    obtain ⟨hf,hv⟩ := (hit (t.atJob i) v).mp hj
    exact ⟨i,Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩),hv⟩
  · rintro ⟨i,hi,hv⟩
    have hf := (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
    exact ⟨index P i,(hit (t.atJob i) v).mpr ⟨hf,hv⟩⟩

theorem needs_ok (t : Bundle P) :
    Post (needs t.data) (150*m+188) 0
      (fun r => r.Fits (Draft.scope (translate t))) := by
  let a := fun i => Run.step (request (t.data.get i)) 16
  have ht := fill_ok (f:=a) (w:=16) (b:=0) (P:=fun i z => z=request (t.data.get i))
    (fun _ => ⟨rfl,le_rfl,le_rfl⟩)
  refine ht.pass (w':=118*m+167) (b':=0) ?_ |>.mono ?_ le_rfl
  · intro z hz
    have he := Slots.build_ok (Exterior.mark z).val
    have hm := Exterior.marked z
    refine ⟨?_, ?_, max_le hm.peak he.peak⟩
    · intro i
      change (Slots.build (Exterior.mark z).val).val.owners.get i = some (0 : Fin 1) ↔ _
      rw [he.val.1,hm.val,←touched]
      simp only [hz]
    · exact (Nat.add_le_add_right (Nat.add_le_add hm.work he.work) 8).trans (by
        unfold Slots.buildW;omega)
  · unfold fillW;omega

end Screening
end Rank2.UniformForest
