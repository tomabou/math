import NR15.Root.Cache

/-! The semantic discrepancy set is exactly the pullback of the
discrepancies at the root of the opposite-color interval table. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Many
open NR53 NR15.Run Finset Engine RangeCheck
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {w : I → ℕ} {a n b : ℕ} {i j : I}
  {m : Mem ℕ} {u : View F} {x : Data F} {U : Bool → Finset ℕ} {D : Bool → Slices}
  {r : Bool → Index} {v : Sides Bank} {q : F}

def arg (u : View F) (v : Sides Bank) (e : I → ℕ) (i j : I) : Call F :=
  ((u,v),e i+1,e j+1)
def forced (K : Matrix I I F) (L : I → H) (w : I → ℕ) (a : ℕ) (i j : I) (q : F) :=
  ∀ S, (denseTrial K L w a).target S → i ∈ S → j ∈ S →
    q ≠ 0 ∧ ∀ x ∉ S, K x j = q * K x i

@[simp] theorem first : left (arg u v e i j) = e i := rfl
@[simp] theorem second : right (arg u v e i j) = e j := rfl
@[simp] theorem view_arg : view (arg u v e i j) = u := rfl
@[simp] theorem chosen : Many.sample (arg u v e i j) = u.2.1.1 (e i) := rfl

theorem Setup.determine (d : Setup K e χ w a n u m U D)
    (p : 2*a < deg K w i) (h : 2*a < deg K w j) :
    forced K L w a i j (scale (arg u v e i j)) := by
  obtain ⟨f,l,c,t,b⟩ := (d.sample i p).1
  have z (k) (s : k < (u.2.1.1 (e i)).1) :
      read (arg u v e i j) ((Many.sample (arg u v e i j)).2 k) =
        (K (f k) j / K (f k) i,w (f k)) := by
    simp only [read,first,second,view_arg,chosen,l k s,d.edge,d.weight]
  unfold scale
  rw [chosen,counts (u:=fun x => K x j/K x i) (w:=w) (v:=f) z]
  intro S y r t₁
  exact consensus_ratio c y.2.1 t b y.1.2.2.2 r t₁ (heavy y.2.1 (by omega))

theorem Setup.delta (d : Setup K e χ w a n u m U D) (g : χ i = χ j) :
    score (job (arg u v e i j) q) u.1.1 (D (χ i)) 1 =
      (diff K i j q).image e ∧ diff K i j q ⊆ live χ (χ i) := by
  have p : diff K i j q ⊆ live χ (χ i) := by
    intro k r
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro h
    exact mem_diff.mp r (by rw [d.white _ _ h,d.white _ _ (h.trans g),mul_zero])
  refine ⟨?_,p⟩
  change RangeCheck.delta u.1.1 (e i) (e j) q (D (χ i) 1) = _
  rw [d.slices]
  ext y
  constructor
  · intro t
    obtain ⟨s,h⟩ := mem_filter.mp t
    obtain ⟨k,r,rfl⟩ := mem_image.mp s
    rw [d.edge,d.edge] at h
    exact mem_image_of_mem _ (mem_diff.mpr h)
  intro t
  obtain ⟨k,r,rfl⟩ := mem_image.mp t
  exact mem_filter.mpr ⟨mem_image_of_mem _ (p r),by rw [d.edge,d.edge]; exact mem_diff.mp r⟩

theorem Setup.ready (d : Setup K e χ w a n u m U D) (g : χ i = χ j) (h : q ≠ 0) :
    Ready (job (arg u v e i j) q) u.1.1 (U (χ i)) (D (χ i)) := by
  have c : Many.color (arg u v e i j) = χ i := d.color i
  unfold job
  rw [c]
  exact ⟨d.shape _,d.norm _,d.member i,show e j ∈ U (χ i) from g.symm ▸ d.member j,
    h,(d.width _).trans_eq d.cap.symm⟩

theorem Setup.valid (d : Setup K e χ w a n u m U D) (g : χ i = χ j)
    (p : 2*a < deg K w i) (f : forced K L w a i j q) {z : Work}
    (r : Emits (Many.sample (arg u v e i j)).1 Stack.zero z.2.2
      (score (job (arg u v e i j) q) u.1.1 (D (χ i)) 1)) :
    Report.Valid (denseTrial K L w a) e (some i) (some j)
      (finish (arg u v e i j) z).2 := by
  have h := d.delta (q:=q) (v:=v) g
  obtain ⟨P,s,u₁,l,y,c⟩ := r
  rw [h.1] at s c
  have k (S) (t : (denseTrial K L w a).target S) (b : i ∈ S) (m : j ∈ S) := (f S t b m).2
  have q₁ := diff_search (q:=q) (t:=denseTrial K L w a) k
  have z₀ : support Stack.zero = ∅ := by simp [support,Stack.zero]
  rw [z₀,empty_union] at u₁
  unfold finish
  dsimp only
  split
  next t =>
    exact ⟨_,q₁,u₁.trans (c t)⟩
  next t =>
    let T := (diff K i j q).filter fun k => e k ∈ P
    have a₁ : P ⊆ T.image e := by
      intro k y
      obtain ⟨j,n,rfl⟩ := mem_image.mp (s y)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨n,y⟩)
    have a₂ := (card_le_card a₁).trans card_image_le
    have a₃ : T ⊆ diff K i j q := filter_subset ..
    have a₄ : a < mass w T :=
      (d.sample _ p).2 T (a₃.trans h.2) (by
        rw [chosen] at t
        simp only [Stack.zero] at l
        omega)
    exact ⟨∅,diff_large (t:=denseTrial K L w a) k (fun _ g => g.2.1) a₃ a₄,Stack.empty _⟩

end NR15.Root.DNS.Many
