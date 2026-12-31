import Rank2.OnlineStrips.Directory
import Rank2.Forest.Reuse

/-! Recover a single row from its component header. Equality of
indices follows from uniqueness in the partition. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8192

namespace Rank2.OnlineStrips
open Forest Forest.Space Online UniformForest UniformForest.Queue OnlineFrame
variable {m p n a b c d w h : ℕ} {I J T : Type} {A B : Wire} {Y Z : Memory m p}
  {e : I → Line m} {q : T → Line m}

variable [Fintype I] {s : Curtain Y e}
open Frame Canvas

variable {l : Stands A Y e}

structure Row (l : Stands A Y e) (i : Line m) where
  flag : Line m → Bool
  test : ∀ j, flag j = true ↔ Hit l (i,j)
  owner : ∀ j (_ : Hit l (i,j)), Ref Y
  unique : ∀ j h, (owner j h).idx = h.choose
  keys : Range (Subtype (fun j => Hit l (i,j)))
  size : keys.items.length ≤ 2*Fintype.card I

namespace Row

theorem exists_iff {i j : Line m} (t : Ref Y) (hi : Y.forest.set t.idx i.1 = true) :
    Hit l (i,j) ↔ j ∈ requested l (some t.idx) := by
  constructor
  · rintro ⟨z,hz⟩
    have ht : t.idx = z := Y.cover.unique hi (in_lines.mp (Finset.mem_product.mp hz).1)
    rw [ht]
    exact (Finset.mem_product.mp hz).2
  intro hj
  exact ⟨t.idx,Finset.mem_product.mpr ⟨in_lines.mpr hi,hj⟩⟩

theorem size_le (s : Curtain Y e) (t : Ref Y) (v : Blob s t) :
    v.keys.items.length ≤ 2*Fintype.card I := by
  rw [v.keys.length,Fintype.card_coe]
  exact (requested_card s.panels t.idx).trans (Nat.mul_le_mul_left _
    (inside_bound _ _))

@[macro_inline] def yes (i : Line m) (t : Ref Y)
    (hi : Y.forest.set t.idx i.1 = true) (v : Blob s t) :
    Row s.panels i := by
  have he (j : Line m) : Hit s.panels (i,j) ↔ j ∈ requested s.panels (some t.idx) :=
    exists_iff t hi
  have hp : (fun j => j ∈ requested s.panels (some t.idx)) =
      (fun j => Hit s.panels (i,j)) := funext fun j => propext (he j).symm

  let K := fun P : Line m → Prop =>
    {z : Range (Subtype P) // z.items.length ≤ 2*Fintype.card I}
  let z := Eq.mp (congrArg K hp) ⟨v.keys,size_le s t v⟩
  exact ⟨v.flag,fun j => (v.exact j).trans (he j).symm,fun _ _ => t,
    fun _ h => Y.cover.unique hi (in_lines.mp (Finset.mem_product.mp h.choose_spec).1),
    z.val,z.property⟩

@[macro_inline] def no (i : Line m) (hn : ∀ j, ¬ Hit l (i,j)) :
    Row l i where
  flag _ := false
  test j := iff_of_false Bool.false_ne_true (hn j)
  owner j h := (hn j h).elim
  unique j h := (hn j h).elim
  keys := ⟨[],.nil,fun z => (hn z.val z.property).elim⟩
  size := Nat.zero_le _

@[macro_inline] def find (x : Layout Y) (d : Directory s) (i : Line m) : Row s.panels i :=
  match he : (x.physical.read i.1).owner with
  | some t =>
    have hx : x.occupied t = true :=
      (x.occupied_iff t).mpr (by
        obtain ⟨j,_,hj⟩ := x.valid.owner_exists he
        exact ⟨j,hj⟩)
    let j := x.ofRoot t hx
    have hu : Y.forest.set j.idx i.1 = true := by
      rw [← j.part x.valid,decide_eq_true_iff]
      exact he
    yes i j hu (d j)
  | none =>
    no i (by
      rintro _ ⟨j,hj⟩
      have hv := x.valid.name j i.1 (in_lines.mp (Finset.mem_product.mp hj).1)
      rw [he] at hv
      contradiction)

end Row
end Rank2.OnlineStrips
