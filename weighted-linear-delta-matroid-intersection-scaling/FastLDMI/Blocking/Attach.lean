import FastLDMI.Blocking.Path

/-!
Freezing and linking roots. Linking is always directed toward the
larger component. Each new link doubles the size used to bound the
length of the affected search paths.
-/

namespace FastLDMI.Blocking.Sparse
open Finset

variable {X K : Type} [Field K] {T U : Store X K} {x r s : X}
    {a b c : K} {k n : ℕ} {z : X → K}

def Keeps (T U : Store X K) := ∀ x, ¬Head T x → U x = T x

theorem Path.append (p : Path T x r a k) (u : Keeps T U) (q : Path U r s b n) :
    Path U x s (a*b) (k+n) := by
  induction p with
  | self => simpa using q
  | @step x y r a d k e p ih =>
    have w : ¬Head T x := by simp [Head,e]
    rw [mul_assoc,show k+1+n = k+n+1 by omega]
    exact .step (by rw [u _ w,e]) (ih q)

theorem Path.retain (p : Path T x r a k) (u : Keeps T U) (q : Head U r) : Path U x r a k := by
  simpa using p.append u (.self q)

theorem Maps.retain (p : Maps T x r) (u : Keeps T U) (q : Head U r) : Maps U x r := by
  obtain ⟨a,k,w⟩ := p
  exact ⟨_,_,w.retain u q⟩

variable [DecidableEq X]

def pin (T : Store X K) (r : X) := Function.update T r ((T r).1,true,none)

def attach (T : Store X K) (r s : X) (c : K) :=
  Function.update (Function.update T r ((T r).1,false,some (s,c)))
    s ((T s).1 + (T r).1,false,none)

omit [Field K] in
theorem pin_head (h : Head T r) : Head (pin T r) x ↔ Head T x := by
  by_cases e : x = r
  · subst x; simpa [pin,Head] using h
  simp [pin,Head,e]

theorem pin_legal (h : Head T r) : Legal (pin T r) z ↔ Legal T z ∧ z r = 0 := by
  constructor
  · intro p
    have e : z r = 0 := by simpa [pin] using p r
    refine ⟨fun x => ?_,e⟩
    by_cases eq : x = r
    · subst x; simp [show (T r).2.2 = none from h,e]
    simpa [pin,eq] using p x
  rintro ⟨p,e⟩ x
  by_cases eq : x = r
  · subst x; simp [pin,e]
  simpa [pin,eq] using p x

theorem pin_fit (h : Fit T) (hr : Head T r) : Fit (pin T r) := by
  have u : Keeps T (pin T r) := by
    intro x n
    have e : x ≠ r := by rintro rfl; contradiction
    simp [pin,e]
  have m (x) : (pin T r x).1 = (T x).1 := by
    by_cases e : x = r
    · subst x; simp [pin]
    simp [pin,e]
  constructor
  · intro x
    obtain ⟨s,a,k,p,nz,le⟩ := h.walk x
    exact ⟨_,_,_,p.retain u ((pin_head hr).mpr p.head),nz,by rw [m]; exact le⟩
  · intro x hx
    obtain ⟨S,g,p⟩ := h.size x ((pin_head hr).mp hx)
    exact ⟨S,by rw [m]; exact g,fun i hi => (p i hi).retain u hx⟩

omit [Field K] in
theorem attach_keeps (hr : Head T r) (hs : Head T s) (c : K) :
    Keeps T (attach T r s c) := by
  intro x n
  have a : x ≠ r := by rintro rfl; contradiction
  have b : x ≠ s := by rintro rfl; contradiction
  simp [attach,a,b]

omit [Field K] in
theorem attach_s (T : Store X K) (r s : X) (c : K) :
    Head (attach T r s c) s := by simp [Head,attach]

theorem attach_r (ne : r ≠ s) (T : Store X K) (c : K) :
    Path (attach T r s c) r s c 1 := by
  have p : (attach T r s c r).2.2 = some (s,c) := by simp [attach,ne]
  simpa using (Path.step p (.self (attach_s T r s c)))

omit [Field K] in
theorem attach_head (hs : Head T s) (ne : r ≠ s) :
    Head (attach T r s c) x ↔ Head T x ∧ x ≠ r := by
  by_cases u : x = s
  · subst x; exact iff_of_true (attach_s ..) ⟨hs,ne.symm⟩
  by_cases v : x = r
  · subst x; simp [attach,Head,ne]
  simp [attach,Head,u,v]

theorem attach_legal (hr : Head T r) (hs : Head T s) (ne : r ≠ s)
    (fr : (T r).2.1 = false) (fs : (T s).2.1 = false) :
    Legal (attach T r s c) z ↔ Legal T z ∧ z r = c * z s := by
  constructor
  · intro p
    refine ⟨fun x => ?_,by simpa [attach,ne] using p r⟩
    by_cases e : x = r
    · subst x; simp [show (T r).2.2 = none from hr,fr]
    by_cases f : x = s
    · subst x; simp [show (T s).2.2 = none from hs,fs]
    simpa [attach,e,f] using p x
  rintro ⟨p,d⟩ x
  by_cases e : x = r
  · subst x; simp [attach,ne,d]
  by_cases f : x = s
  · subst x; simp [attach]
  simpa [attach,e,f] using p x

theorem attach_fit (h : Fit T) (hr : Head T r) (hs : Head T s)
    (ne : r ≠ s) (nz : c ≠ 0) (small : (T r).1 ≤ (T s).1) :
    Fit (attach T r s c) := by
  let U := attach T r s c
  have u : Keeps T U := attach_keeps hr hs c
  have mass : (U s).1 = (T s).1 + (T r).1 := by simp [U,attach]
  have head : Head U s := attach_s ..
  have step : Path U r s c 1 := attach_r ne _ _
  constructor
  · intro i
    obtain ⟨v,a,k,p,e,le⟩ := h.walk i
    by_cases f : v = r
    · subst v
      refine ⟨_,_,_,p.append u step,mul_ne_zero e nz,?_⟩
      rw [mass,pow_succ]
      omega
    have ht : Head U v := (attach_head hs ne).mpr ⟨p.head,f⟩
    refine ⟨_,_,_,p.retain u ht,e,?_⟩
    by_cases eq : v = s
    · subst v; rw [mass]; omega
    simpa [U,attach,eq,f] using le
  · intro v hv
    obtain ⟨old,vr⟩ := (attach_head hs ne).mp hv
    obtain ⟨S,m,p⟩ := h.size v old
    by_cases eq : v = s
    · subst v
      obtain ⟨R,l,q⟩ := h.size r hr
      have dis : Disjoint S R := by
        rw [disjoint_left]
        intro i hi hj
        obtain ⟨_,_,a⟩ := p i hi
        obtain ⟨_,_,b⟩ := q i hj
        exact ne (b.unique a)
      refine ⟨S ∪ R,?_,?_⟩
      · rw [card_union_of_disjoint dis,mass]; omega
      intro i hi
      rcases mem_union.mp hi with g|g
      · exact (p _ g).retain u head
      obtain ⟨_,_,w⟩ := q _ g
      exact ⟨_,_,w.append u step⟩
    exact ⟨S,by simpa [attach,eq,vr] using m,fun i hi => (p i hi).retain u hv⟩

end FastLDMI.Blocking.Sparse
