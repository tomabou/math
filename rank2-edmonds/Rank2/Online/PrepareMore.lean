import Rank2.Online.Mount

/-! Preparing a range may involve both a captured dictionary lookup and
a traversal of the range. Charge the former separately and the latter
against a lower bound on the ensuing source work. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {I J α : Type} {A B : Wire} {N n a b c d r u v : ℕ}

theorem Credit.prepareMore (h : Credit N c a r u) (hr : n ≤ r)
    (hv : v ≤ listCost d n+b*16384) :
    Credit N (c+d) (a+d+b+1) r (v+u+16) := by
  have hlin := listCost_rate (b:=d) (show n ≤ N+r by omega)
  have hlog := Nat.mul_le_mul_left b (rate_large (N+r))
  have h₁ := hv.trans (Nat.add_le_add hlin hlog)
  have h₂ : Credit N (c+d) (a+d+b) r (v+u) := by
    refine (Nat.add_le_add h₁ h).trans ?_
    rw [← Nat.add_mul,← Nat.add_mul]
    apply Nat.mul_le_mul_right
    rw [Nat.add_mul c,Nat.mul_succ d]
    have := Nat.mul_le_mul_left d hr
    omega
  exact h₂.charge (by decide)

@[macro_inline] def EC.prepareMore {p : Code A B} {i : I} (t : Unit → Run I)
    (he : (t ()).val = i) (hw : (t ()).work ≤ listCost d n+b*16384) (hz : (t ()).peak=0)
    (e : ∀ j, j=i → EC p c a) (hp : AtLeast p n) :
    EC p (c+d) (a+d+b+1) where
  run h x :=
    let u := t ()
    let v := (e u.val he).run h x
    ⟨v.val,u.work+v.work+16,max u.peak v.peak⟩
  ok := by
    intro K _ _ N h x y hx
    have ht := (e _ he).ok h hx
    exact ⟨ht.rep,by simp only [hz,Nat.zero_max,ht.peak],ht.paid.prepareMore (hp h y) hw⟩
  same := by
    intro K _ _ h g x
    have ht := (e _ he).same h g x
    exact ⟨ht.1,congrArg (fun v => (t ()).work+v+16) ht.2⟩

@[macro_inline] def EF'.prepareMore {v : J → α} {p : Flow A B α} {i : I} (t : Unit → Run I)
    (he : (t ()).val = i) (hw : (t ()).work ≤ listCost d n+b*16384) (hz : (t ()).peak=0)
    (e : ∀ j, j=i → EF' p v c a) (hp : AtLeast p.finish n) :
    EF' p v (c+d) (a+d+b+1) where
  run h x :=
    let u := t ()
    let r := (e u.val he).run h x
    ⟨r.val,u.work+r.work+16,max u.peak r.peak⟩
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨s,w,ht,hr,hc⟩ := (e _ he).ok h hx
    have hn := hp h y
    rw [ht.finish] at hn
    simp only [hz,Nat.zero_max]
    exact ⟨s,w,ht,hr,hc.prepareMore hn hw⟩
  same := by
    intro K _ _ h g x
    have ht := (e _ he).same h g x
    exact ⟨ht.1,congrArg (fun w => (t ()).work+w+16) ht.2⟩

theorem listCost_mono {n m a b : ℕ} (ha : a ≤ b) (hn : n ≤ m) :
    listCost a n ≤ listCost b m :=
  Nat.mul_le_mul ha (Nat.mul_le_mul (Nat.mul_le_mul_left _ (limit_mono hn))
    (Nat.add_le_add_right hn 1))

end Rank2.Online
