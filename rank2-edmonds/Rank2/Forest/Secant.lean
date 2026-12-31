import Rank2.Forest.DescentCost
import Rank2.Forest.Allocation

/-!
# Full variation descent with simultaneous ascent
The resulting program produces a single regular position witnessing
an exterior condition for each assigned obligation, using at most
the varying support and the two preselected vertices of each link.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Secant
open Internal Circuit Duo Component Code
open scoped Classical

variable {m d h n s : ℕ} {J T : Type} [Fintype J] {L : Capacity}
    {E : Engine d m J} {c : J}

abbrev Scheme (d m : ℕ) (J T : Type) :=
  ∀ (A : Wire) (I : Type) [Fintype I] [Online.Address I] (N : Node m I), Code A (Point d) →
    Desk A m J T (count N.area) → Desk A m J T (count N.area) → Reply A m I

def idle {A : Wire} {I : Type} (q : Code A (Point m)) (hi : IsEmpty I) : Reply A m I :=
  .send (fun i => (hi.false i).elim) q

theorem single_axis {B : Support m} (h : count B = 1) :
    ∃ i, axesList B = [i] ∧ Only B i := by
  obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp ((axes_length B).trans h)
  refine ⟨i,hi,(axes_mem _ _).mp (by simp [hi]),?_⟩
  intro j hj
  have := (axes_mem B j).mpr hj
  simpa [hi] using this

def start (hd : 15 ≤ d) (E : Engine d m J) (T : Type) (c : J) (s : ℕ) : Scheme d m J T :=
  fun _ I _ _ N Z q _ =>
    if hi : IsEmpty I then idle q.center hi else
    Flow.after (allocate m) <| match axesList N.axes with
    | [j] => leaf E Z N c q j hd s
    | _ => Flow.fail

def recurse (E : Engine d m J) (c : J) (ih : Scheme d m J T) : Scheme d m J T :=
  fun A I _ _ N Z q r =>
    if hi : IsEmpty I then idle q.center hi else
      Flow.after (allocate m) <| (descend E Z N c q r).bind fun f =>
        let z := carry N J Z
        let p := original N q
        let k := near N q
        let j := far N r
        let left := ih (Down A N J) _ (N.left f) z
          (p.narrow (N.left_in f)) (k.narrow (N.left_in f))
        let right := ih (Down A N J) _ (N.right f) z
          (k.narrow (N.right_in f)) (j.narrow (N.right_in f))
        rise E z N c p f left right

def solve (hd : 15 ≤ d) (E : Engine d m J) (T : Type) (c : J) (s : ℕ) :
    ℕ → Scheme d m J T
  | 0 => start hd E T c s
  | n+1 => recurse E c (solve hd E T c s n)

def Correct (d m h n s : ℕ) (L : Capacity) (c : J) (p : Scheme d m J T) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K)
    (A : Wire) (I : Type) [Fintype I] [Online.Address I] (N : Node m I)
    (Z : Code A (Point d)) (q r : Desk A m J T (count N.area))
    (a : A K) (P Q : Palette m J T K) (x y : Fin m → K) (z : Fin d → K),
    Alphabet g L Z a z →
    Loaded g L (n+1) q a P x (points N.area) →
    Loaded g L (n+1) r a Q y (points N.area) →
    Stage.Bounded g h x → Stage.Bounded g h y → Diff N c P x Q y →
    count N.area ≤ L.size → 1024*N.mass ≤ L.length →
    count N.axes ≤ 2^n → Fintype.card I ≤ 2^s →
    Arrives g (p A I N Z q r) a (Answer N g L c P x) (cost L n s N.mass) L.peak

theorem idle_ok {A : Wire} {I K : Type} [Fintype I] [Online.Address I] [Field K] [DecidableEq K]
    {N : Node m I} {g : Gauge K} {a : A K} {P : Palette m J T K} {x : Fin m → K}
    {q : Desk A m J T (count N.area)} {w : ℕ} (hi : IsEmpty I)
    (hE : Rated E L) (hp : Loaded g L n q a P x (points N.area)) :
    Arrives g (idle q.center hi) a (Answer N g L c P x) w L.peak :=
  Arrives.send (hp.desk.center.run.weaken (Nat.zero_le _) hE.height_le)
    ⟨fun i => (hi.false i).elim,Offer.origin hp.point _
      (rules_clear.mpr fun i => (hi.false i).elim)⟩

theorem start_ok (hd : 15 ≤ d) (hE : Rated E L) (hL : Limits L h) :
    Correct d m h 0 s L c (start hd E T c s) := by
  intro K _ _ g A I _ _ N Z q r a P Q x y z hz hp _ hx _ hu hs hv hn ht
  unfold start
  split
  · next hi => exact idle_ok hi hE hp
  · next hi =>
    have : Nonempty I := not_isEmpty_iff.mp hi
    have hh := hu.some_axis
    rw [pow_zero] at hn
    obtain ⟨i,he,hi'⟩ := single_axis (B := N.axes) (by omega)
    rw [he]
    have hw : 656*Fintype.card I ≤ L.length := by unfold Node.mass at hv; omega
    have hm : 0 < N.mass := by unfold Node.mass;omega
    have he := leaf_cost N L s hm
    have ha := hE.affordable
    exact earmark (by omega) (leaf_ok hd hE hL hp hz hx hu hi' hs hw ht)


theorem recurse_ok {ih : Scheme d m J T} (hE : Rated E L) (hL : Limits L h)
    (hih : Correct d m h n s L c ih) :
    Correct d m h (n+1) s L c (recurse E c ih) := by
  intro K _ _ g A I _ _ N Z q r a P Q x y z hz hp hq hx hy hu hs hv hn ht
  unfold recurse
  split
  · next hi => exact idle_ok hi hE hp
  · next hi =>
    have : Nonempty I := not_isEmpty_iff.mp hi
    have hm : 0 < N.mass := by have := hu.some_axis; unfold Node.mass; omega
    have hd := descended hE hL hz hp hq hx hy hu hs hv
    refine earmark (w:=cost L (n+1) s N.mass - 3*L.rate) ?_ ?_
    · have ha := hE.affordable
      have hh := step_cost L N hm
      have hs' : 12000*N.mass*L.rate ≤ cost L (n+1) s N.mass := by
        unfold cost
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_right
        nlinarith
      omega
    refine (Flows.bind (b := L.peak) hd ?_).weaken (by omega)
    intro f b w hw
    obtain ⟨hb,hb₀,⟨R,S,u,t,he,hb₁,hb₂,hf⟩⟩ := hw.1
    have h₁ := N.left_in f
    have h₂ := N.right_in f
    have hl := (bisect N.axes).halves hn
    have hsz := sizes f
    have hv' := N.mass_split f
    have hA := hih K g _ _ (N.left f) _ _ _ b P R x u z hb
      (hb₀.narrow h₁) (hb₁.narrow h₁) hx he.small (he.left hu hf) (h₁.count_le.trans hs)
      (by omega) hl.1 (by omega)
    have hB := hih K g _ _ (N.right f) _ _ _ b R S u t z hb
      (hb₁.narrow h₂) (hb₂.narrow h₂) he.small he.small' (he.right hu hf) (h₂.count_le.trans hs)
      (by omega) hl.2 (by omega)
    have hr := rise_ok hE hb hb₀ he hs hv hA hB
    refine Flows.change hr fun _ _ _ h => ⟨h.1,?_⟩
    have hx := Nat.add_le_add hw.2 h.2
    have he := recursion_cost L N f hm n s
    omega

theorem solve_ok (hd : 15 ≤ d) (hE : Rated E L) (hL : Limits L h) :
    Correct d m h n s L c (solve hd E T c s n) := by
  induction n with
  | zero => exact start_ok hd hE hL
  | succ n ih => exact recurse_ok hE hL ih

end Rank2.Forest.Secant
