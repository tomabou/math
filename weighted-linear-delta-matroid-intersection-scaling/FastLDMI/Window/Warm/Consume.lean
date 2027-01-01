import FastLDMI.Window.Warm.Process

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l w : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {L : List (Signed V)} {k₀ : V → ℕ}

theorem Running.consume {a : Signed V}
    (r : Running C z E M q c p κ A B k₀ (a::L) s y) :
    Processed C z E M q c p κ A B k₀ L s a (y.consume C z p k₀ a) := by
  obtain ⟨⟨n,P,R,h,v,w,k⟩,x,m⟩ := r
  cases a with
  | inr i =>
    obtain ⟨t,u,y₀⟩ := h.save w k v
    simp only [List.map_cons,List.sum_cons,ifLive,zero_add] at x m
    refine ⟨s,⟨⟨n,P,R,t,y₀,w.marker,u⟩,x,m⟩,Evolve.stay _ _,Progress.same ..,le_rfl,?_⟩
    simp only [Notebook.consume,Notebook.save,steps,List.length_nil,List.length_cons]
    omega
  | inl i =>
    by_cases b : z.on i
    · obtain ⟨a,w₀⟩ := w.pick (C := C) b h.book.ordered
      simp only [List.map_cons,List.sum_cons,ifLive,if_pos b] at x m
      obtain ⟨t,y₀⟩ := h.paid a v (A := A) (B := B) (by omega) (by omega)
      simp only [Notebook.consume,if_pos b,steps,List.length_nil,List.length_cons]
      refine ⟨t,⟨⟨_,_,_,y₀.frontier,y₀.tracked,w₀,y₀.capture w h.clean.valid b k⟩,?_,?_⟩,
        y₀.progress,y₀.price,y₀.add,?_⟩
      · simp only [y₀.reserve]; omega
      · simp only [y₀.jobs]; omega
      have f := y₀.cost
      simp only [ifLive,if_pos b,fee,mul_add] at f ⊢
      omega
    simp only [List.map_cons,List.sum_cons,ifLive,if_neg b,zero_add] at x m
    simp only [Notebook.consume,if_neg b,steps,List.length_nil,List.length_cons]
    refine ⟨s,⟨⟨_,_,_,h,v,w.discard b,k.keep⟩,x,m⟩,Evolve.stay _ _,Progress.same ..,le_rfl,?_⟩
    simp only
    omega

theorem fee_le (u : Persists s t) (a : Signed V) :
    ifLive z (fee C z κ q s) a ≤ ifLive z (fee C z κ q t) a := by
  cases a
  · simp only [ifLive]
    split
    · apply Nat.add_le_add_left
      apply Nat.mul_le_mul_left
      exact Nat.add_le_add_right (Nat.add_le_add_left (net_mono u _) _) _
    exact le_rfl
  exact le_rfl

theorem drain_cost {a b u v y x k l z m : ℕ}
    (g : a ≤ u + unit κ*((y-x)+k)+50) (h : b ≤ v + unit κ*(m+1+(z-y)+l))
    (e : x ≤ y) (t : y ≤ z) :
    a+b+21 ≤ u+v+unit κ*(m+1+1+(z-x)+(k+l)) := by
  have b := minimum κ
  rw [show m+1+1+(z-x)+(k+l) = ((y-x)+k)+(m+1+(z-y)+l)+1 by omega,
    mul_add,mul_add,mul_one]
  omega

end
end FastLDMI.Gliding
