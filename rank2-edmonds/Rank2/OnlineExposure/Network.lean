import Rank2.OnlineExposure.Roads

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExposure
open Online Internal Internal.Cut Expose Expose.Play Expose.Device Audit
open Internal.Bridge (frames)
open Audit.Play (Recorded Directed)
open Rank2.Prime (Edge)
open Rank2.Forest

variable {m d k L c a b : ℕ} {A B : Wire}
variable {K I J : Type} {N n l i w j u : ℕ} {D : Wire}
variable {G : Roads m} {P Q : Claim m} {R : Request m} {hd : 6 ≤ d}
  {X Y : Set (Fin m)} {x y r t o : Fin m} {p : Grow.Parent m} {α β : MaskBits m}
  {f : Gear d m (frames m)}


namespace Program

def snapshot (o : Fin m) (v : PairAt m → Bool) : Ticket d m k (Grow.Parent m) :=
  Search.build o (fun i j => v (i,j)) (wholeSet m) (point o)

theorem Cert.snapshot {v : PairAt m → Bool}
    {q : Grow.Parent m → Script d m (frames m)}
    (hk : ∀ R : Roads m, ∀ s : Recorded R o, Wins f R 0 b (start m) (q s.parent)) :
    Cert f 0 (m*m*unitFee (frames m) + Device.bill f 0 b)
      (withClaim (initialRequest m) (allAnswers readEdge v)) (Program.snapshot o v q) := by
  let E := Audit.Play.relation v
  refine receive (S := Grow.Forest E {o} Set.univ) ?_ ?_
  · intro K _ _ g x M he
    obtain ⟨R,hR⟩ := snapshot_road (v:=v) o he.1 (fun p _ => he.2 p)
    have hr : Reaches Set.univ {o} E := by
      intro T ht hu hn
      obtain ⟨i,hi,j,hj,h⟩ := R.linked.edge ht ⟨o,hu rfl⟩ hn
      exact ⟨i,hi,j,hj,hR _ h⟩
    unfold Program.snapshot
    exact (Search.build_ok (g:=g) (z:=x) (B:=Emergence m) o
      (e:=fun i j => v (i,j)) rfl all_set point_set hr (Set.subset_univ _)).weaken
        (fun _ h => h) (Nat.mul_le_mul_left _ (Dispatch.rate_le _)) le_rfl
  intro p h
  refine Cert.infer (hk h.span (Audit.Play.record h)) ?_
  intro K _ M he
  have e : Opening M := he.1
  have hs : ∀ i ∈ Set.univ, ∀ j ∈ Set.univ, E i j → E j i := by
    intro i _ j _ h
    exact (he.2 (j,i)).mpr ((system e.local_ e.active).symm ((he.2 (i,j)).mp h))
  exact useRoad (G:=h.span) (v:=v) (fun ⟨_,_⟩ ht => h.edge hs ht) ⟨he.1,fun p _ => he.2 p⟩

def network (k : ℕ) (hd : 6 ≤ d) (x r y : Fin m) : Ticket d m k (Grow.Parent m) :=
  fun q => dense k hd (fun _ => inspect d k (Nat.zero_lt_of_lt x.isLt) (arcList x r)
    (fun v => Search.build x (fun i j => v (i,j)) (omitPoint r) (pair x y) q))

theorem Wins.network {q : Grow.Parent m → Script d m (frames m)}
    (he : ∀ {K : Type} [Field K] {W : Cells m K}, P K W → Edge W x r ∧ x ≠ y ∧ y ≠ r)
    (hk : ∀ N : Net x r y, ∀ a : Directed N,
      Wins f G i b (add P (openNet N)) (q a.parent)) :
    Wins f G i (m*m+(m*m+(m*m+b))) P (Program.network (frames m) hd x r y q) := by
  unfold Program.network
  apply Wins.dense
  apply Wins.inspect
  intro v
  let E := Audit.Play.relation v
  refine Program.pay (S := Grow.Forest E {x,y} {r}ᶜ) ?_ ?_
  · intro K _ _ g w W hw
    obtain ⟨hx,hxy,hy⟩ := he hw.1.1
    obtain ⟨N,hn⟩ := Net.exist hw.1.2 hx hxy hy hw.2
    have hr : Reaches {r}ᶜ {x,y} E := N.linked.mono (fun _ _ h => hn _ h)
    have hx' : x ≠ r := by
      rintro rfl
      exact hx (hw.1.2.1.diag _)
    exact Search.build_ok x rfl omit_set pair_set hr
      (Set.insert_subset hx' (Set.singleton_subset_iff.mpr hy))
  intro p hp
  refine Wins.infer ?_ (hk hp.net ⟨p,rfl⟩)
  exact fun e => ⟨e.1.1,fun {u t} ht => (e.2 (u,t)).mp (hp.arrow ht).2.2⟩

theorem Wins.measured (o : Fin m) (v : PairAt m → Bool)
    {q : PairAt m → Script d m (frames m)}
    (he : ∀ {K : Type} [Field K] {W : Cells m K}, P K W → ∃ z, v z = true)
    (hk : ∀ z, v z = true → Wins f G i b P (q z)) :
    Wins f G i (m*m+b) P (Search.pick o v q) := by
  refine Program.pay ?_ hk
  intro K _ _ g w W hw
  exact Search.pick_ok o v (he hw)

def compare (α β : MaskBits m) (yes no : Unit → Script d m k) : Script d m k :=
  Search.equal α β (fun t => if t then yes () else no ())

theorem Wins.compare (o : Fin m) (hX : carrier α = X) (hY : carrier β = Y)
    {yes no : Unit → Script d m (frames m)}
    (hy : X = Y → Wins f G i b P (yes ())) (hn : X ≠ Y → Wins f G i b P (no ())) :
    Wins f G i (m+b) P (Program.compare α β yes no) := by
  subst X Y
  unfold Program.compare
  refine Program.pay (S := fun a => a = true ↔ carrier α = carrier β) ?_ ?_
  · intro K _ _ g w W _
    exact Search.equal_ok o α β
  intro a ha
  cases a
  · exact hn (fun e => Bool.false_ne_true (ha.mpr e))
  exact hy (ha.mp rfl)


end Program

end Rank2.OnlineExposure
