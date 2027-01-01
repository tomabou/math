import FastLDMI.Window.Crown.Vote

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM Arms.Dag
noncomputable section
namespace Crown
variable {V K : Type} [DecidableEq V]
  {i j h k p : V} {C H J D : Finset V} {m g : V → V} {l z : List V}
  {n u : ℕ} {v : Axis V}

def mask (v : Axis V) (p : V → Result Bool) :=
  let y := Pulse.mask v fun i => Pulse.invoke (p i)
  (⟨y.val,y.time+steps [.read,.read,.write]⟩ : Result (Finset V))

theorem mask_ok (v : Axis V) (p : V → Result Bool) (e : ∀ i, (p i).value ↔ i ∈ C)
    (h : ∀ i, (p i).cost ≤ n) :
    (mask v p).value = C ∧ (mask v p).cost ≤ 7+v.len*(n+5) := by
  refine ⟨?_,?_⟩
  · ext i; simp [mask,Pulse.mask_val,Axis.mem_bits,Pulse.invoke,e]
  have z := Pulse.mask_le v (p:=fun i => Pulse.invoke (p i)) (n:=1+n)
    (fun i => Nat.add_le_add_left (h i) _)
  simp only [mask,steps,List.length_nil,List.length_cons]
  rw [show 1+n+4=n+5 by omega] at z; omega

def sub (v : Axis V) (C D : Finset V) :=
  mask v fun i => ⟨decide (i ∈ C ∧ i ∉ D),
    steps [.read,.read,.read,.read,.read,.read,.jump,.jump,.write]⟩

theorem sub_ok (v : Axis V) (C D : Finset V) :
    (sub v C D).value = C \ D ∧ (sub v C D).cost ≤ 7+v.len*14 :=
  mask_ok v _ (n:=9) (by simp) (fun _ => le_rfl)

def fiber (v : Axis V) (C : Finset V) (m : V → V) (h : V) :=
  mask v fun i => ⟨decide (i ∈ C ∧ m i = m h),
    steps [.read,.read,.read,.read,.read,.read,.read,.read,.read,.jump,.jump,.write]⟩

theorem fiber_ok (v : Axis V) (C : Finset V) (m : V → V) (h : V) :
    (fiber v C m h).value = part C m h ∧ (fiber v C m h).cost ≤ 7+v.len*17 :=
  mask_ok v _ (n:=12) (by simp) (fun _ => le_rfl)

def groups (v : Axis V) (m : V → V) (C : Finset V) (h : V) :=
  let a := poll v m C h
  let x := fiber v C m a.value
  let y := sub v C x.value
  (⟨(x.value,y.value),a.cost+x.cost+y.cost+
    steps [.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.write,.write]⟩ :
    Result (Finset V × Finset V))

theorem groups_ok (v : Axis V) (m : V → V) (h₀ : h ∈ C) :
    let r := groups v m C h
    Major C m r.value.1 ∧ r.value.2 = C \ r.value.1 ∧ r.cost ≤ 100*(v.len+1) := by
  obtain ⟨_,q,p⟩ := poll_ok v m h₀
  obtain ⟨u,x⟩ := fiber_ok v C m (poll v m C h).value
  obtain ⟨r,y⟩ := sub_ok v C (part C m (poll v m C h).value)
  simp only [groups,u,r,steps,List.length_cons,List.length_nil]
  exact ⟨q,trivial,by omega⟩

end Crown

end
end FastLDMI.Gliding
