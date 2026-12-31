import Rank2.UniformForest.Endpoint

/-! Compact the selected endpoints once. Every row map is then
obtained from the inverse address and a fixed number of projections. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Exterior

variable {I : Type} {σ : I ↪ Fin m} {e : I → StripTest m p}

def road (x : Tags m p) : Run (Road m) :=
  let y := mark x
  let d := Slots.build y.val
  ⟨⟨1,d.val,0,(Slots.build_ok y.val).val.2⟩,
    y.work+d.work+8,max y.peak d.peak⟩

variable {x : Tags m p}

theorem coverage [Fintype I] (hx : Packed σ e x) :
    Post (road x) (118*m+167) 0 (fun r => r.Fits (StripTest.region e)) := by
  have he := Slots.build_ok (mark x).val
  have hm := marked x
  refine ⟨?_, ?_, max_le hm.peak he.peak⟩
  · intro i
    change (Slots.build (mark x).val).val.owners.get i = some (0 : Fin 1) ↔ _
    rw [he.val.1,hm.val,StripTest.region,areas_iff]
    constructor
    · rintro ⟨j,v,hj,hi⟩
      have : j ∈ Set.range σ := by
        by_contra h
        rw [hx.absent j h] at hj
        contradiction
      obtain ⟨k,rfl⟩ := this
      rw [hx.atRoot] at hj
      obtain rfl := Option.some.inj hj
      exact ⟨k,by simp,by simpa [Internal.pairMask] using hi⟩
    · rintro ⟨k,_,hi⟩
      exact ⟨σ k,e k,hx.atRoot k,by simpa [Internal.pairMask] using hi⟩
  · exact (Nat.add_le_add_right (Nat.add_le_add hm.work he.work) 8).trans (by
      unfold Slots.buildW;omega)

def pair (v : StripTest m p) (r : Road m) : Option (Fin 2 → Fin r.size) := do
  let i ← r.seek v.i
  let j ← r.seek v.j
  return fun a => if a=0 then i else j

theorem got [Fintype I] {r : Road m} (hr : r.Fits (StripTest.region e)) (i : I) :
    pair (e i) r = some (fun k => Fin.cast hr.card.symm (StripTest.rowMap e i k)) := by
  have hi := StripTest.axes_in e i 0
  have hj := StripTest.axes_in e i 1
  simp [Micro.axes] at hi hj
  rw [pair,hr.seek hi,hr.seek hj]
  simp only [Option.bind_some,bind,pure,Option.some.injEq]
  funext k
  by_cases hk : k=0 <;> simp [hk,StripTest.rowMap,Micro.axes]

end Exterior
end Rank2.UniformForest
