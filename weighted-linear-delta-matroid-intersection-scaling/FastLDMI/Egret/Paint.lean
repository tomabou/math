import FastLDMI.Egret.Patch

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Egret
open Global.Finder Arms Polar Reef Crag Ibis
noncomputable section
variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x y : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d t : Finset U}
    {L : Ledger U V K} {e z : Ink U V K} {P R Z : List (Ink U V K)}
    {pick : Ink U V K → Finset U}
variable {g₀ : Rules S B f q h k p L pick} [DecidableEq K]
variable {J A : List U} {tag : Ink U V K → U}
variable {b : Labels k Z J tag} {τ : Labels k L.entries J tag}
    {ρ : U → ℤ} {m : Heavy.Machine U K} {γ n c N : ℕ} {w₀ : Axis U}
    {T : Folio U V K} {Y : List (Stub U V)}
variable {D : List U} {v : Pool k Z A} {o : List.Forall₂ (Match n) Z Y}
open Pulse
variable {C : Context U V K} {send : Send U K} {fast : Fast L send n}
    {J₀ : List U} {X : Site V K} {c₀ d₀ b₀ n₀ : ℕ} {j₀ : Carries C X L T c₀ d₀ b₀ n₀}
variable {align : (special L.entries).map tag = A}


def paint (w₀ : Axis U) (send : Send U K) (q : U → ℤ) (k : U) (a : ℤ)
    (A J : List U) := do
  let x ← tab w₀ (Pulse.read q)
  let y ← Pulse.put x k a
  walk (patch w₀ send q A) y J

include fast
theorem paint_time (w₀ : Axis U) (q : U → ℤ) (k : U) (a : ℤ) (A J : List U) :
    (paint w₀ send q k a A J).time ≤
      13+w₀.len*7+J.length*(27+w₀.len*11+n+A.length*57) := by
  have u := tab_le w₀ (p:=Pulse.read q) (n:=3) (fun _ => le_rfl)
  have r := walk_le (patch_time (fast:=fast) w₀ q A)
    (Pulse.put (tab w₀ (Pulse.read q)).val k a).val J
  rw [paint,bind_time,bind_time]
  simp only [Pulse.put] at *
  ring_nf at r ⊢;omega

include align

theorem trace (D : List U) (ρ : U → ℤ) (i : U) :
    let v := (walk (patch w₀ send q A) ρ D).val i
    (ρ i = v ∧ ∀ j ∈ D, ∀ e ∈ special L.entries, e.vec j ≠ 0 → tag e ≠ i) ∨
    ∃ e ∈ special L.entries, ∃ j ∈ D, e.vec j ≠ 0 ∧ tag e = i ∧ q j = v := by
  induction D generalizing ρ with
  | nil => exact .inl ⟨rfl,by simp⟩
  | cons j D ih =>
    simp only [walk,bind_val,ref_val]
    rcases ih (patch w₀ send q A ρ j).val with ⟨a,b⟩|⟨e,v,y,m,h⟩
    · rcases patch_rule (fast:=fast) align a with ⟨u,t⟩|⟨e,v,x⟩
      · exact .inl ⟨u,by rw [List.forall_mem_cons];exact ⟨t,b⟩⟩
      exact .inr ⟨e,v,j,List.mem_cons_self,x⟩
    exact .inr ⟨e,v,y,List.mem_cons_of_mem _ m,h⟩

include τ g₀

theorem witnessed (m : e ∈ special L.entries) : ∃ j ∈ J, e.vec j ≠ 0 := by
  obtain ⟨x,_,p⟩ := g₀.useful.first (List.mem_of_mem_filter m)
  by_contra! u
  apply p.ne
  have z : e.vec = 0 := by
    funext j
    by_cases y : j ∈ J
    · exact u _ y
    exact g₀.hides _ ((τ.outside _).mp y) _ m
  rw [act,z,dotProduct_zero]

theorem paint_ok (w₀ : Axis U) (a : ℤ) :
    Rates k L.entries J tag q a (paint w₀ send q k a A J).val := by
  have y (i : U) := trace (w₀:=w₀) (q:=q) (fast:=fast) (align:=align)
    J (Function.update q k a) i
  rw [paint,bind_val,bind_val]
  change Rates k L.entries J tag q a
    (walk (patch w₀ send q A) (Function.update q k a) J).val
  constructor
  · rcases y k with ⟨b,_⟩|⟨e,m,i,_,_,b,_⟩
    · rw [← b,Function.update_self]
    exact (Labels.available (b:=τ) (List.mem_of_mem_filter m) b).elim
  · intro i n
    rcases y i with ⟨b,_⟩|⟨e,m,_,_,_,b,_⟩
    · rw [← b,Function.update_of_ne (show i ≠ k from fun e => n (e.symm ▸ τ.blank))]
    subst i
    exact (n ((guest (τ:=τ) (List.mem_of_mem_filter m)).mpr m)).elim
  intro e m i n
  rcases y (tag e) with ⟨_,u⟩|⟨z,b,j,_,h,v,g⟩
  · obtain ⟨j,b,r⟩ := witnessed (g₀:=g₀) (τ:=τ) (align:=align) (fast:=fast) m
    exact (u _ b _ m r rfl).elim
  have ez := Labels.inject (b:=τ) (List.mem_of_mem_filter b) (List.mem_of_mem_filter m) v
  subst z
  obtain ⟨t,o,_⟩ := g₀.hue e (List.mem_of_mem_filter m)
  exact (o _ n).trans ((o _ h).symm.trans g)

end
end FastLDMI.Egret
