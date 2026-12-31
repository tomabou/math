import Rank2.Internal.AuditColumn

/-! A comparison strategy which invokes charged programs also for
building the graph certificates and choosing the crossings and trails.
All numerical operations are inherited from the exposure rules. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Play
open Internal Internal.Cut Expose Expose.Play Expose.Device
open Internal.Bridge (frames)
open scoped Classical

variable {m d n b i : ℕ} {x y r t u v l o : Fin m} {G : Roads m}
    {f : Gear d m (frames m)} {P : Claim m} {B : Crown x y r}

theorem first (s : Recorded G o) (a : CrownInfo B)
    (n : ℕ) (hn : m ≤ B.X.ncard+n) (hi : i+n ≤ m) :
    game f G i ((9*m+5)*n+phaseTwo m) B.top := by
  induction n generalizing B i with
  | zero => have := proper B.X B.outside; omega
  | succ n ih =>
    rw [show (9*m+5)*(n+1)+phaseTwo m =
      m+(m+(7*m+5+((9*m+5)*n+phaseTwo m))) by rw [Nat.mul_succ]; omega]
    apply compare x B.X {r}ᶜ
    · intro he
      apply (rules f G).finish x y r
      exact fun e => .inl ⟨r,fun j hj => e.adjacent _ (he.symm ▸
        (show j ∈ ({r}ᶜ : Set (Fin m)) from hj))⟩
    intro he
    apply cross a.net B.first B.second B.outside he
    intro u hu t ht _ ha
    exact row s a hu ht ha (by omega) (by omega)
      (fun _ d hD => ih d (by omega) (by omega))

def phaseOne (m : ℕ) := m*m+(m*m+(m*m+(m+((9*m+5)*m+phaseTwo m))))

theorem begin (s : Recorded G o) (x y r : Fin m) :
    game f G 0 (phaseOne m) (seed x y r) := by
  have h := rules f G
  by_cases hn : x ≠ y ∧ x ≠ r ∧ y ≠ r
  · apply network x r y (fun e => ⟨e.1.left,e.2.1,e.2.2.2⟩)
    intro N d
    apply init_pair x y hn.1
    intro T a hT
    let B : Crown x y r := ⟨{x,y},by simp,by simp,by simp [hn.2.1.symm,hn.2.2.symm],T,N⟩
    refine h.infer ?_ (first s (B := B) ⟨a,d⟩ m (by omega) (by omega))
    intro K _ W e
    refine ⟨e.2,?_,?_⟩
    · intro j hj
      rcases Set.mem_insert_iff.mp hj with hj|hj
      · subst j; exact e.1.1.left
      have he : j = y := hj
      subst j; exact e.1.1.right
    intro i j hij
    rcases hT hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e.1.1
    exact e.1.1.swap
  exact h.impossible x (fun e => hn e.2)

def rounds (m : ℕ) := m*m+(m*m+(m+(1+phaseOne m)))

theorem strategy (s : Recorded G o) : game f G 0 (rounds m) (start m) := by
  have h := rules f G
  have he : Fintype.card (PairAt m) = m*m := by simp [PairAt]
  unfold rounds
  apply h.known
  conv => arg 4; lhs; rw [←he]
  apply h.inspect (fun p : PairAt m => Tag.large p.1 p.2)
  intro a
  apply measured o a
  · intro K _ W d
    obtain ⟨y,x,hx⟩ := d.1.1
    exact ⟨(y,x),(d.2 (y,x)).mpr hx⟩
  rintro ⟨y,x⟩ hx
  let T := {i | a (y,i) = true}
  by_cases hy : y ∈ T
  · apply h.pay (b := 1+phaseOne m) (by omega)
    apply h.check (Trio y y y)
    exact h.impossible y (fun e => Good.distinct e.2 (x := 0) (u := 0)
      ((e.1.2 (y,y)).mp hy) rfl)
  apply border s (Set.subset_univ T) ⟨x,hx⟩ (fun h => hy (h.symm ▸ Set.mem_univ _))
  intro u hu r hr hut
  apply h.check (Trio u y r)
  exact h.infer (fun e => initial e.2 (e.1.1.2 hut) ((e.1.2 (y,u)).mp hu)
    (not_not.mp (fun f => hr.2 ((e.1.2 (y,r)).mpr f)))) (begin s u y r)

theorem startup (f : Gear d m (frames m)) (o : Fin m) :
    Expose.Device.Solves f 0
      (m*m*askFee (frames m) + (m*m*unitFee (frames m) + bill f 0 (rounds m)))
      (initialRequest m) := by
  have he : (Finset.univ : Finset (PairAt m)).card = m*m := by simp [PairAt]
  conv => arg 3; lhs; lhs; rw [←he]
  apply allBits _ readEdge
  intro a
  exact snapshot o (fun _ s => strategy s)

theorem budget (m : ℕ) : m*m+rounds m ≤ 3*capacity m := by
  unfold rounds phaseOne phaseTwo capacity second
  nlinarith

end Rank2.Audit.Play
