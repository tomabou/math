import FastLDMI.Shoal.Gate

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Shoal
open Arms Polar Port Gale Coast Star
open Arms.Portal
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d H : Finset V}
    {f g x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}

variable {l r : List V} {D E : List (Slot V K)}

open TF
variable {m : V → V} {n : ℕ} {F : Book V K n} {j₀ : Fin n → V}

open Dag Stop
variable {I : Type} [Fintype I] [LinearOrder I] {v : I → V → K} {d₀ : I → Finset V}
    {M L₀ N₀ : List (Band I V K)} {e e' : Stop V n} {a a' w : Finset I}
    {C : Board I K} {X₀ : Band I V K} {i₀ j₁ : I}

namespace Stages


theorem later (b : Stages h q B A g v d₀ (L₀ ++ N₀) s C)
    (n : Lane h q B A.zone (sites L₀) u)
    (k : Journey h B u (sites N₀) s)
    (f : ∀ X ∈ N₀, ∀ i ∈ X.via, ∀ a, ¬Pass C v g X i a) :
    Coast.Later h B A g u := by
  induction N₀ generalizing L₀ u with
  | nil =>
    rw [k.last]
    exact b.ended
  | cons Y N ih =>
    obtain ⟨w,a,rfl,c,t⟩ := k.step
    have e := b.enter n a c
    have y : (L₀ ++ [Y]) ++ N = L₀ ++ Y :: N := by simp
    have l := ih (y.symm ▸ b) e t (fun _ v => f _ (.tail _ v))
    exact Strip.fail ⟨l,e.mirror⟩ ((b.gate n c.disjoint e l).fail (f _ (.head _)))

variable {T : List (I × I)} {d₁ : I × I}

theorem silent (b : Stages h q B A g v d₀ M s C) (e : Schedule M T)
    (f : ∀ j ∈ T, Refuted (symbols C) (TF.row v g) univ j) :
    ¬sees h B A.zone A.normal g := by
  have z : Coast.Later h B A g A.zone := by
    refine later (L₀ := []) (by simpa using b) (Coast.init (q := q)
      b.route.lane.mirror.pair A B h).lane b.route.lane.journey ?_
    intro X u i n a
    exact f _ (e.has u n) _ (subset_univ _)
  rintro ⟨u,m,l,k⟩
  obtain ⟨i,n⟩ := nonempty_of_test k
  exact z _ ⟨m,l,⟨_,n⟩⟩ (not_disjoint_iff.mpr ⟨_,n,m n⟩) k

theorem first (b : Stages h q B A g v d₀ M s C) (e : Schedule M T)
    (w : FirstPair (symbols C) (TF.row v g) univ T d₁)
    (o : Opt (cols C v g) univ (cols C v g d₁.1) (cols C v g d₁.2) a)
    (w' : H ⊆ s) (l : List V) : Best H l h B A g (decode d₀ a d₁.2) := by
  obtain ⟨u,t,y,p'⟩ := w
  obtain ⟨X,m,y',i⟩ := (e.tags d₁).mp (by rw [y];simp)
  have higher (Y) (u : Y ∈ M) j (k : j ∈ Y.via) (v' : d₁.2 < j) (a) :
      ¬Pass C v g Y j a :=
    p' _ (e.higher y u k v') _ (subset_univ _)
  rw [y'] at o
  obtain ⟨P,R,rfl⟩ := List.append_of_mem m
  have z := b.route.lane
  rw [sites,List.map_append,List.map_cons] at z
  obtain ⟨_,c,j⟩ := z.split
  obtain ⟨s',a,rfl,t,w⟩ := j.journey.step
  have r := b.enter c a t
  have eq : (P ++ [X]) ++ R = P ++ X :: R := by simp
  have d := later (eq.symm ▸ b) r w (fun Y n k z =>
    higher Y (List.mem_append_right _ (.tail _ n)) k z
      ((b.aligned.split.2.1.cons.1 _ n).via i z))
  exact Strip.restore ⟨d,r.mirror⟩ (w'.trans w.sub) l
    ((b.gate c t.disjoint r d).finish i o (higher X m))

end Stages


end
end FastLDMI.Shoal
