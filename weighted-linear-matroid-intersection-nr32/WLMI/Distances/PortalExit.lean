import WLMI.Arrays.Scatter

/-! # Crossing distances when the second representation is the partition matrix

Only the unassigned columns of the first representation need to be
factored. The search never asks for the value of a matched column.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Portal
open Function Near Layer Three
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d h k l N : ℕ}
  {i j u v : Fin n} {e f : Fin (n+n)} {s t : Key}
  {D : Tab K n (n+n)} {S : Pair K n (n+n)}
  {U : Half.Part K n (n+n) d} {w : Wt (n+n)} {p : Prices n}
  {z : Tree n (n+n)}

abbrev Labels (n : ℕ) := Lab n (n+n) × Lab n (n+n)
def labels (S : Pair K n (n+n)) : Labels n := (S.1.2,S.2.2)

structure Fits (S : Pair K n (n+n)) (U : Half.Part K n (n+n) d) : Prop where
  part : S.2.1 = partition K n
  dot : ∀ i e, S.2.2 (untag e).1 ≠ some e → U.1 i ⬝ᵥ U.2 e = S.1.1 i e

def route (a : Lab (n+n) n) (b : Lab n (n+n)) (j : Fin n) :=
  (a ((b j).getD (tag (j,false)))).getD j

def receiver (b : Lab n (n+n)) (U : Half.Part K n (n+n) d) (w : Wt (n+n))
    (p : Prices n) (e : Fin (n+n)) : Site K d :=
  (price (p.2 (untag e).1) - bid (gaps w e),
   if b (untag e).1 = some e then 0 else U.2 e)

def board (a : Lab (n+n) n) (L : Labels n) (U : Half.Part K n (n+n) d)
    (w : Wt (n+n)) (p : Prices n) : Net K n d :=
  (Half.join (receiver L.2 U w p) (fun _ : Fin n => (0,0)),
   (fun i => (price (p.1 i),if L.1 i = none then U.1 i else 0)),
   (fun j => (price (p.1 (route a L.2 j)),U.1 (route a L.2 j))),
   fun j => decide (L.2 j = none))

def net (L : Labels n) (U : Half.Part K n (n+n) d) (w : Wt (n+n)) (p : Prices n) :=
  board (locate L.1) L U w p

theorem match_group (hv : Valid D (partition K n) S) (g : Fits S U)
    (hj : S.2.2 j = some e) : j = (untag e).1 := by
  have h := hv.bb j e hj j
  rw [g.part,partition,ite_eq_left rfl] at h
  by_contra hn; simp [hn] at h

theorem hit_group (g : Fits S U) (ha : Arc S i j e) : j = (untag e).1 := by
  by_contra hn; have hb := ha.2
  simp [g.part,partition,hn] at hb

theorem match_route (hv : Valid D (partition K n) S)
    (hm : Matched S i j e) : route (locate S.1.2) S.2.2 j = i := by
  simp [route,hm.2,locate_ok hv.ba hm.1]

theorem unused (hv : Valid D (partition K n) S) (hs : SearchOK S (gaps w) p z)
    (ha : Arc S i j e) (hi : z.1 i = some s) (hj : z.2.1 j = none) :
    S.2.2 j ≠ some e := by
  intro he
  obtain ⟨u,hu⟩ := hv.back he
  have h : i = u := by
    by_contra hn
    exact ha.1 (by rw [hv.ba u e hu i,ite_eq_right hn])
  subst u
  rw [hs.same _ _ _ ⟨hu,he⟩,hj] at hi; contradiction

@[simp] theorem parent_column (e : Fin (n+n)) : parent (Fin.castAdd n e) = (untag e).1 := by
  simp only [parent,finSumFinEquiv_symm_apply_castAdd,Sum.elim_inl]

def row (U : Half.Part K n (n+n) d) (p : Prices n) (i : Fin n) (s : Key) : Site K d :=
  (s + price (p.1 i),U.1 i)

theorem represented (hv : Valid D (partition K n) S) (hs : SearchOK S (gaps w) p z)
    (hi : z.1 i = some s) {U : Half.Part K n (n+n) d} :
    ∃ x, active (net (labels S) U w p) z.2.1 x ∧ x.1 = row U p i s := by
  let M := net (labels S) U w p
  cases he : S.1.2 i with
  | none =>
    have h := hs.src i he
    rw [hi] at h; cases h
    exact ⟨Three.root M i,.inl ⟨_,rfl⟩,by simp [Three.root,M,net,board,labels,he,row]⟩
  | some f =>
    obtain ⟨j,hj⟩ := hv.mate he
    rw [hs.same _ _ _ ⟨he,hj⟩] at hi
    exact ⟨offer M j s,.inr ⟨_,_,hi,rfl⟩,by
      simp only [Three.offer,M,net,board,labels,match_route hv (show Matched S i j f from ⟨he,hj⟩),row]⟩

theorem represents (hv : Valid D (partition K n) S) (hs : SearchOK S (gaps w) p z)
    {x : Point K n d} (hx : active (net (labels S) U w p) z.2.1 x)
    (hn : x.1.2 ≠ 0) : ∃ i s, z.1 i = some s ∧ x.1 = row U p i s := by
  rcases hx with ⟨i,rfl⟩|⟨j,s,hj,rfl⟩
  · have hi : S.1.2 i = none := by
      by_contra h
      simp [Three.root,net,labels,board,h] at hn
    exact ⟨i,0,hs.src i hi,by simp [Three.root,net,labels,board,hi,row]⟩
  · cases he : S.2.2 j with
    | none => rw [hs.dst _ he] at hj; contradiction
    | some f =>
      obtain ⟨i,hi⟩ := hv.back he
      have hm : Matched S i j f := ⟨hi,he⟩
      exact ⟨i,s,(hs.same _ _ _ hm).trans hj,by
        simp only [Three.offer,net,labels,board,match_route hv hm,row]⟩

theorem cross (hv : Valid D (partition K n) S) (g : Fits S U)
    (hs : SearchOK S (gaps w) p z) (ha : Arc S i j e)
    (hi : z.1 i = some s) (hj : z.2.1 j = none) :
    Reach (net (labels S) U w p) z.2.1 j (s+slack (gaps w) p i j e) := by
  have h := hit_group g ha
  subst j
  have hu := unused hv hs ha hi hj
  obtain ⟨x,hx,hx'⟩ := represented (U := U) hv hs hi
  refine ⟨x,Fin.castAdd n e,hx,parent_column e,hj,?_,?_⟩
  · simpa only [hx',net,board,Half.joinL,receiver,labels,ite_eq_right hu,row,g.dot i e hu] using ha.1
  · simp only [Conga.cost,hx',row,net,labels,board,Half.joinL,receiver,slack,add_assoc]

theorem crosses (hv : Valid D (partition K n) S) (g : Fits S U)
    (hs : SearchOK S (gaps w) p z) (h : Reach (net (labels S) U w p) z.2.1 j t) :
    ∃ i e, OpenEdge S (gaps w) p z (t,j,i,e) := by
  obtain ⟨x,a,hx,rfl,hj,hn,rfl⟩ := h
  have hz : x.1.2 ≠ 0 := by intro he; rw [he,zero_dotProduct] at hn; contradiction
  obtain ⟨i,s,hi,hx'⟩ := represents hv hs hx hz
  obtain ⟨b,rfl⟩ := (finSumFinEquiv (m := n+n) (n := n)).surjective a
  cases b with
  | inr j => simp [net,board] at hn
  | inl e =>
    simp only [finSumFinEquiv_apply_left,parent_column] at hj hn ⊢
    simp only [hx',net,board,labels,Half.joinL,receiver,row] at hn
    have hu : S.2.2 (untag e).1 ≠ some e := by
      intro he; simp [he] at hn
    rw [ite_eq_right hu,g.dot i e hu] at hn
    exact ⟨i,e,⟨hn,by simp [g.part,partition]⟩,hj,s,hi,by
      simp only [Conga.cost,hx',row,net,labels,board,Half.joinL,receiver,slack,add_assoc]⟩

theorem first (hv : Valid D (partition K n) S) (g : Fits S U)
    (hs : SearchOK S (gaps w) p z) (h : First (net (labels S) U w p) z.2.1 j t) :
    ∃ i e, Cheapest S (gaps w) p z (t,j,i,e) := by
  obtain ⟨i,e,he⟩ := crosses hv g hs h.1
  exact ⟨i,e,he,fun a hi hj => h.2 _ _ (cross hv g hs a hi hj)⟩

end WLMI.Portal
end

/-! # Uniqueness of the truncated prices from the partition search -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Portal
open Function Near Layer Three
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d h k l N : ℕ}
  {i j u v : Fin n} {e f : Fin (n+n)} {s t : Key}
  {D : Tab K n (n+n)} {S : Pair K n (n+n)}
  {U : Half.Part K n (n+n) d} {w : Wt (n+n)} {p : Prices n}
  {z : Tree n (n+n)}

def leftPrice (a : Lab n (n+n)) (q : Dists n) (i : Fin n) : Option Key :=
  if a i = none then some 0 else q (untag ((a i).getD (tag (i,false)))).1

def reconstruct (a : Lab n (n+n)) (p : Prices n) (z : Result n) : Prices n :=
  realPrices (liftPrices p (leftPrice a z.1,z.1,fun _ : Fin n =>
    (none : Option (Fin n × Fin (n+n)))) (z.2.getD 0))

theorem reconstruct_ok (hv : Valid D (partition K n) S) (g : Fits S U)
    (hs : SearchOK S (gaps w) p z) (t : Key) :
    reconstruct S.1.2 p (z.2.1,some t) = realPrices (liftPrices p z t) := by
  have he : leftPrice S.1.2 z.2.1 = z.1 := by
    funext i
    cases h : S.1.2 i with
    | none => simp [leftPrice,h,hs.src _ h]
    | some e =>
      obtain ⟨j,hj⟩ := hv.mate h
      rw [hs.same _ _ _ ⟨h,hj⟩]
      simp [leftPrice,h,match_group hv g hj]
  unfold reconstruct
  dsimp only
  rw [he]; rfl

def Trail (S : Pair K n (n+n)) (w : Wt (n+n)) (p : Prices n) (q : Dists n) :=
  ∃ z : Tree n (n+n), z.2.1 = q ∧ SearchOK S (gaps w) p z

variable [DecidableEq K] {a b : ℕ} (H : Fast.TreeCost K (Fin n) n a b)

theorem laws (hv : Valid D (partition K n) S) (g : Fits S U)
    (hs : NonnegSlack S (gaps w) p)
    {R : Finset (Fin (n+n))} (hc : Common D (partition K n) R)
    (hr : R.card = n) (hf : 0 < defect S) :
    Laws (net (labels S) U w p) (Trail S w p)
      (fun y => reconstruct S.1.2 p y = adjust H S w p.1 p.2) := by
  constructor
  · exact ⟨initial S.1.2,rfl,initial_of_nonneg hs⟩
  · rintro _ ⟨z,rfl,hz⟩ hn
    have h : cheapest S (gaps w) p z = none := by
      cases he : cheapest S (gaps w) p z with
      | none => rfl
      | some x =>
        obtain ⟨ha,hj,s,hi,_⟩ := cheapest_mem he
        exact (hn _ _ (cross hv g hz ha hi hj)).elim
    have hu := hz.cut hv h R hc
    unfold defect at hf
    omega
  · rintro _ j t ⟨z,rfl,hz⟩ h hb
    obtain ⟨i,e,he⟩ := first hv g hz h
    have h' : SinkPath S (gaps w) p z t :=
      ⟨hz,i,j,e,he,of_decide_eq_true hb⟩
    exact (reconstruct_ok hv g hz t).trans (h'.adjust H hv hs).symm
  · rintro _ j t ⟨z,rfl,hz⟩ h hb
    obtain ⟨i,e,he⟩ := first hv g hz h
    cases hj : S.2.2 j with
    | none => simp [net,board,labels,hj] at hb
    | some f =>
      obtain ⟨u,hu⟩ := hv.back hj
      exact ⟨extend z j t i e u,rfl,hz.extend_nonneg hv hs he ⟨hu,hj⟩⟩

end WLMI.Portal
end
