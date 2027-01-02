import NR15.Run.Station

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}


namespace Flow
variable {S : Type} {B i j a m : ℕ}
  {xs ys zs ws : List X} {buf arr : Mem X}
  {s u v : S} {z : X}


open Pipe
variable {p : Motion S X} {r : Work S X} {K A ρ : ℝ}
  {l L w : List (Mem X)} {seat : Seat S X} {δ : ℝ}

variable {ok : S → Prop} {pad : Mem X}

variable {q : Tick S X Y} {pr : Print S X Y} {ds : List Y}

variable {a₀ : Rates S Y} {label : Y → X}

theorem Station.align (h : Station p q pr ok n B K ρ a₀ label)
    (o : ok s) (g : Tape p s xs ys v) (e : ys.length ≤ m) (w : Shows buf xs) :
    ∃ u i l t, Path q ok a₀ n ρ s buf u i l t ∧ l.length = m ∧ xs.length ≤ i ∧
      (m = ys.length → u = v ∧ i = xs.length) ∧ ∃ zs, l.map label = ys ++ zs := by
  induction g generalizing m buf with
  | done s =>
    cases m with
    | zero => exact ⟨_,_,_,_,.nil o,rfl,le_rfl,fun _ => ⟨rfl,rfl⟩,[],rfl⟩
    | succ m =>
      obtain ⟨u,i,l,t,k,b⟩ := h.more o buf (m+1)
      exact ⟨_,_,_,_,k,b,Nat.zero_le _,by simp,_,rfl⟩
  | @spin s u v xs ys x z g ih =>
    obtain ⟨y,t,i,rfl⟩ := h.normal o z (buf 0) (by simp)
    cases m with
    | zero => simp at e
    | succ m =>
      have w' : Shows (later buf false) xs := by simpa [Shows,later,pull] using w
      obtain ⟨u,j,l,t',c,d,b,same,zs,k⟩ := ih i.within (Nat.succ_le_succ_iff.mp e) w'
      refine ⟨_,_,_,_,.cons i c,by simp [d],by simpa [pull] using b,?_,zs,by simp [k]⟩
      simpa [pull] using same
  | @next s u v xs ys x y z g ih =>
    obtain ⟨a,t,i,rfl⟩ := h.normal o z (buf 0)
      (fun j z => by obtain rfl := Option.some.inj z;exact w 0 (by simp))
    cases m with
    | zero => simp at e
    | succ m =>
      have w' : Shows (later buf true) xs := by
        intro i hi
        simp only [later,pull,↓reduceIte,Nat.add_comm 1]
        exact w (i+1) (by simpa)
      obtain ⟨u,j,l,t',c,d,b,same,zs,k⟩ := ih i.within (Nat.succ_le_succ_iff.mp e) w'
      refine ⟨_,_,_,_,.cons i c,by simpa using d,by simpa [pull,Nat.add_comm] using b,?_,zs,by simp [k]⟩
      intro e
      obtain ⟨rfl,rfl⟩ := same (Nat.succ.inj e)
      simp [pull,Nat.add_comm]

theorem Station.safe (h : Station p q pr ok n B K ρ a₀ label) :
    Safe p (settle q pr) ok n B K ρ := by
  refine ⟨h.pos,h.base,h.fee,?_⟩
  intro s buf xs ys v o g e w
  obtain ⟨u,i,l,t,k,f,c,same,zs,z⟩ := h.align o g e w
  obtain ⟨m,a,b,j,d⟩ := k.sound
  obtain ⟨_,l₀⟩ := h.enough s o
  have v₀ := (h.enough u a).1
  have positive : 0 ≤ load a₀.price l := List.sum_nonneg fun _ y => by
    obtain ⟨x,w,rfl⟩ := List.mem_map.mp y
    exact h.cells _ (b x w)
  have le := m.length
  rw [f] at le d
  let C := t + load a₀.price l + a₀.fixedFee
  obtain ⟨out,t₀,k⟩ := h.print s o l b f C (by unfold C; linarith [le.2,Nat.cast_nonneg (α:=ℝ) B])
  refine ⟨u,i,out,C,⟨l,t,m,f,by unfold C;linarith [h.low],k⟩,a,c,le.1,j,?_,?_,?_,fun e => same e.symm⟩
  · unfold C; linarith [le.2,h.low]
  · unfold C;linarith only [d,l₀,v₀]
  rw [z] at t₀
  intro i hi
  exact (t₀ i (by simp;omega)).trans (List.getElem_append_left hi)

end Flow

end NR15.Run
