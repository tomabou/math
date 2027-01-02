import NR15.DP.ForwardStep

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.DP
open Finset
variable {F : Type} [Field F] {P Q D E R V S : Finset ℕ} {A : Columns F}
    {x y a b c d θ φ f : Col F} {s t : F} {i j : ℕ}

theorem Pair.change (h : Pair V A a b P) (e : ∀ j ∈ P, c j = a j) :
    Pair V A c b P := by
  refine ⟨h.two,fun x q r w => h.inject x q ?_ w⟩
  exact (read_congr (fun _ _ => rfl) (fun j hj => (e j hj).symm)).trans r

theorem Ends.forward (e : Ends R a b i) (g : Triangle R V A) (live : Alive R V A)
    (ord : Ordered R V) (hr : i ∈ R) (v : a i ≠ 0) (z : b i = 0)
    (h : Best R (Pair V A a b) P)
    (ih : ∀ (c d : Col F) (Q : Finset ℕ), (∀ j ∈ R, i ≤ j → c j = 0 ∧ d j = 0) →
      Best R (Pair V A c d) Q → Forward R V A c d Q) :
    Forward R V A a b P := by
  have hb : Present R b := by_contra fun w => h.ok.swap.nonzero
    (fun j hj => not_present.mp w _ (h.sub hj))
  by_cases hi : i ∈ V
  · rcases compare_all g live ord (A i) b with ⟨C,k,r⟩|⟨Q,w⟩
    · have np : i ∉ P := by
        intro pi
        exact k.no_pair r ((erase_subset ..).trans h.sub) (e.pivot g hi hr v z h.ok h.sub pi)
      obtain ⟨U,l,m⟩ := C.add hi hr k
      let c := Function.update a i 0
      have q : ∀ j ∈ R, i ≤ j → c j = 0 ∧ b j = 0 := by
        intro j hj le
        rcases le.eq_or_lt with rfl|lt
        · exact ⟨Function.update_self ..,z⟩
        exact ⟨(Function.update_of_ne lt.ne' _ _).trans (e _ hj lt).1,(e _ hj lt).2⟩
      have u (j) (hj : j ∈ P) : c j = a j :=
        Function.update_of_ne (show j ≠ i from fun r => np (r ▸ hj)) _ _
      have bt : Best R (Pair V A c b) P := by
        refine ⟨h.sub,h.ok.change u,?_⟩
        intro X sub ok
        have er := ok.below g sub q
        exact h.top X sub (ok.change (fun j hj => (Function.update_of_ne
          (er j hj).ne _ _).symm))
      apply (ih _ _ _ q bt).transfer
      intro j hj x p
      have out := (hj.map (c:=b) (d:=a) (fun _ _ _ t => t.swap)).outside
        h.ok.swap h.sub (r.up l)
      have ne : j ≠ i := fun a => out (by rw [m,a]; exact mem_insert_self ..)
      refine ⟨p.transit,?_,p.second⟩
      exact (read_congr (fun _ _ => rfl) u).trans
        (p.first.trans (Function.update_of_ne ne _ _).symm)
    · have eq := h.unique (e.best g hi hr v z w)
      rw [eq]
      exact e.forward_insert g hi hr v z w (ih _ _ _ (e.lower g hi z) w)
  obtain ⟨j,t⟩ := hb.peak
  rw [h.unique (e.base g ord hr hi v z t)]
  exact e.forward_base hr v z t

theorem Ends.forward_first (e : Ends R a b i) (g : Triangle R V A) (live : Alive R V A)
    (ord : Ordered R V) (hr : i ∈ R) (v : a i ≠ 0) (h : Best R (Pair V A a b) P)
    (ih : ∀ (c d : Col F) (Q : Finset ℕ), (∀ j ∈ R, i ≤ j → c j = 0 ∧ d j = 0) →
      Best R (Pair V A c d) Q → Forward R V A c d Q) : Forward R V A a b P := by
  let t := b i / a i
  have e' : Ends R a (b - t • a) i := by
    intro j hj l
    obtain ⟨r,s⟩ := e _ hj l
    simp [r,s]
  exact (e'.forward g live ord hr v (by simp [t,div_mul_cancel₀ _ v])
    (h.transfer fun _ _ => (pair_sub _).symm) ih).unsub

theorem Best.forward (h : Best R (Pair V A a b) P) (g : Triangle R V A)
    (live : Alive R V A) (ord : Ordered R V) : Forward R V A a b P := by
  suffices ∀ n : ℕ, ∀ (c d : Col F) (Q : Finset ℕ), (∀ j ∈ R, n ≤ j → c j = 0 ∧ d j = 0) →
      Best R (Pair V A c d) Q → Forward R V A c d Q by
    apply this (R.sup id + 1) _ _ _ _ h
    exact fun j hj l => False.elim ((Nat.not_succ_le_self _) (l.trans (le_sup (f:=id) hj)))
  intro n
  induction n with
  | zero =>
    intro c d Q e w
    exact False.elim (w.ok.nonzero (fun j hj => (e j (w.sub hj) (Nat.zero_le _)).1))
  | succ i ih =>
    intro c d Q e w
    by_cases r : i ∈ R ∧ (c i ≠ 0 ∨ d i ≠ 0)
    · obtain ⟨hr,v|v⟩ := r
      · exact Ends.forward_first e g live ord hr v w ih
      · exact (Ends.forward_first (a:=d) (b:=c) (fun j hj l => (e _ hj l).symm)
          g live ord hr v w.swap ih).swap
    apply ih _ _ _ _ w
    intro j hj l
    rcases l.eq_or_lt with rfl|lt
    · exact ⟨by_contra fun q => r ⟨hj,.inl q⟩,by_contra fun q => r ⟨hj,.inr q⟩⟩
    exact e _ hj lt

theorem Forward.stays_zero (u : Forward R V A a b P) (pr : P ⊆ R)
    (w : Reach R V A a b P i) (p : Project V A a b P i x)
    (z : ∀ j ∈ R, i ≤ j → c j = 0) : act P i x c = 0 := by
  rw [act,z _ w.row.1 le_rfl,zero_sub,neg_eq_zero]
  apply sum_eq_zero
  intro j hj
  rcases le_total j i with l|l
  · rw [u _ w _ p _ hj l,zero_mul]
  rw [z _ (pr hj) l,mul_zero]

end NR15.DP
