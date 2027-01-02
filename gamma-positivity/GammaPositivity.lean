/-
γ-positivity for the polar duals of symmetric edge polytopes (Cairn Commons claim C-353).

Self-contained: uses only the Lean 4 core library, no Mathlib.

Made by Claude (Anthropic), working with Kyle McCormick.
-/
namespace SEP

/-! ## Sequences: multiplication by z, 1+z, 1/(1-z) on coefficient sequences -/

abbrev Sq := Nat → Nat

def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | t+1 => sumTo f t + f (t+1)

def Zs (f : Sq) : Sq
  | 0 => 0
  | t+1 => f t

def Pl (f : Sq) : Sq := fun t => f t + Zs f t
def Sm (f : Sq) : Sq := fun t => sumTo f t
def dl : Sq
  | 0 => 1
  | _+1 => 0
def conv (f g : Sq) : Sq := fun t => sumTo (fun k => f k * g (t-k)) t
def En (f : Sq) : Sq := fun t => t * f t
def Ad (f g : Sq) : Sq := fun t => f t + g t

theorem sumTo_congr {f g : Nat → Nat} : ∀ t, (∀ k, k ≤ t → f k = g k) → sumTo f t = sumTo g t
  | 0, h => h 0 (Nat.le_refl _)
  | t+1, h => by
    simp only [sumTo]
    rw [sumTo_congr t (fun k hk => h k (by omega)), h (t+1) (Nat.le_refl _)]

theorem sumTo_add (f g : Nat → Nat) : ∀ t, sumTo (fun k => f k + g k) t = sumTo f t + sumTo g t
  | 0 => rfl
  | t+1 => by simp only [sumTo]; rw [sumTo_add f g t]; omega

theorem sumTo_zero : ∀ t, sumTo (fun _ => 0) t = 0
  | 0 => rfl
  | t+1 => by simp only [sumTo]; rw [sumTo_zero t]

theorem sumTo_succ' (f : Nat → Nat) : ∀ t, sumTo f (t+1) = f 0 + sumTo (fun k => f (k+1)) t
  | 0 => rfl
  | t+1 => by
    show sumTo f (t+1) + f (t+1+1) = f 0 + (sumTo (fun k => f (k+1)) t + f (t+1+1))
    rw [sumTo_succ' f t]; omega

theorem conv_Zl (f g : Sq) : conv (Zs f) g = Zs (conv f g) := by
  funext t
  cases t with
  | zero => simp [conv, sumTo, Zs]
  | succ t =>
    show sumTo _ (t+1) = sumTo _ t
    rw [sumTo_succ']
    simp only [Zs, Nat.zero_mul, Nat.zero_add]
    apply sumTo_congr; intro k hk
    have : t + 1 - (k+1) = t - k := by omega
    rw [this]

theorem conv_Zr (f g : Sq) : conv f (Zs g) = Zs (conv f g) := by
  funext t
  cases t with
  | zero => simp [conv, sumTo, Zs]
  | succ t =>
    show sumTo _ t + f (t+1) * Zs g (t+1-(t+1)) = sumTo _ t
    have h0 : t+1-(t+1) = 0 := by omega
    rw [h0]; simp only [Zs, Nat.mul_zero, Nat.add_zero]
    apply sumTo_congr; intro k hk
    have : t + 1 - k = (t - k) + 1 := by omega
    rw [this]

theorem conv_Al (f f' g : Sq) : conv (Ad f f') g = Ad (conv f g) (conv f' g) := by
  funext t; simp only [conv, Ad, Nat.add_mul]; exact sumTo_add _ _ t

theorem conv_Ar (f g g' : Sq) : conv f (Ad g g') = Ad (conv f g) (conv f g') := by
  funext t; simp only [conv, Ad, Nat.mul_add]; exact sumTo_add _ _ t

theorem conv_0l (g : Sq) : conv (fun _ => 0) g = fun _ => 0 := by
  funext t; simp only [conv, Nat.zero_mul]; exact sumTo_zero t

theorem conv_0r (g : Sq) : conv g (fun _ => 0) = fun _ => 0 := by
  funext t; simp only [conv, Nat.mul_zero]; exact sumTo_zero t

theorem Sm_eq (f : Sq) : Sm f = Ad (Zs (Sm f)) f := by
  funext t; cases t with
  | zero => simp [Sm, sumTo, Ad, Zs]
  | succ t => rfl

theorem Sm_unique (K f : Sq) (h : K = Ad (Zs K) f) : K = Sm f := by
  funext t
  induction t with
  | zero => rw [h]; simp [Ad, Zs, Sm, sumTo]
  | succ t ih => rw [h]; show K t + f (t+1) = Sm f t + f (t+1); rw [ih]

theorem conv_Sl (f g : Sq) : conv (Sm f) g = Sm (conv f g) := by
  apply Sm_unique
  rw [← conv_Zl, ← conv_Al, ← Sm_eq]

theorem conv_Sr (f g : Sq) : conv f (Sm g) = Sm (conv f g) := by
  apply Sm_unique
  rw [← conv_Zr, ← conv_Ar, ← Sm_eq]

theorem Pl_eq (f : Sq) : Pl f = Ad f (Zs f) := rfl

theorem conv_Pl (f g : Sq) : conv (Pl f) g = Pl (conv f g) := by
  rw [Pl_eq, Pl_eq, conv_Al, conv_Zl]

theorem conv_Pr (f g : Sq) : conv f (Pl g) = Pl (conv f g) := by
  rw [Pl_eq, Pl_eq, conv_Ar, conv_Zr]

theorem conv_dl (g : Sq) : conv dl g = g := by
  funext t
  cases t with
  | zero => simp [conv, sumTo, dl]
  | succ t =>
    show sumTo _ (t+1) = _
    rw [sumTo_succ']; simp only [dl, Nat.zero_mul, Nat.one_mul, Nat.sub_zero]
    rw [sumTo_zero]; omega

theorem Zs_Ad (f g : Sq) : Zs (Ad f g) = Ad (Zs f) (Zs g) := by
  funext t; cases t <;> rfl

theorem Sm_Ad (f g : Sq) : Sm (Ad f g) = Ad (Sm f) (Sm g) := by
  funext t; exact sumTo_add _ _ t

theorem Zs_Pl (f : Sq) : Zs (Pl f) = Pl (Zs f) := by
  rw [Pl_eq, Pl_eq, Zs_Ad]

theorem Zs_Sm (f : Sq) : Zs (Sm f) = Sm (Zs f) := by
  apply Sm_unique; rw [← Zs_Ad, ← Sm_eq]

theorem Pl_Sm (f : Sq) : Pl (Sm f) = Sm (Pl f) := by
  rw [Pl_eq, Pl_eq, Sm_Ad, Zs_Sm]

/-- `z^j (1+z)^k / (1-z)^N` as a coefficient sequence. -/
def Bs (j k N : Nat) : Sq := Nat.repeat Zs j (Nat.repeat Pl k (Nat.repeat Sm N dl))

theorem rep_succ {α : Type} (F : α → α) (n : Nat) (x : α) : Nat.repeat F (n+1) x = F (Nat.repeat F n x) := rfl

theorem rep_comm {α : Type} (F H : α → α) (h : ∀ x, F (H x) = H (F x)) :
    ∀ n x, F (Nat.repeat H n x) = Nat.repeat H n (F x)
  | 0, _ => rfl
  | n+1, x => by rw [rep_succ, rep_succ, h, rep_comm F H h n x]

theorem Z_Bs (j k N : Nat) : Zs (Bs j k N) = Bs (j+1) k N := rfl

theorem P_Bs (j k N : Nat) : Pl (Bs j k N) = Bs j (k+1) N := by
  unfold Bs; rw [rep_comm Pl Zs (fun x => (Zs_Pl x).symm)]; rfl

theorem S_Bs (j k N : Nat) : Sm (Bs j k N) = Bs j k (N+1) := by
  unfold Bs
  rw [rep_comm Sm Zs (fun x => (Zs_Sm x).symm), rep_comm Sm Pl (fun x => (Pl_Sm x).symm)]; rfl

theorem conv_Bs (j k N j' k' N' : Nat) :
    conv (Bs j k N) (Bs j' k' N') = Bs (j+j') (k+k') (N+N') := by
  induction j with
  | succ j ih => rw [← Z_Bs, conv_Zl, ih, Z_Bs]; congr 1; omega
  | zero =>
    induction k with
    | succ k ih => rw [← P_Bs, conv_Pl, ih, P_Bs]; congr 1; omega
    | zero =>
      induction N with
      | succ N ih => rw [← S_Bs, conv_Sl, ih, S_Bs]; congr 1; omega
      | zero => show conv dl _ = _; rw [conv_dl]; simp

/-- Cone of non-negative combinations of `z^j (1+z)^k / (1-z)^N` with `2j+k = e`. -/
inductive G (e N : Nat) : Sq → Prop
  | zero : G e N (fun _ => 0)
  | add {f g : Sq} : G e N f → G e N g → G e N (Ad f g)
  | base (j k : Nat) : 2*j+k = e → G e N (Bs j k N)

theorem G_smul {e N : Nat} {f : Sq} (h : G e N f) : ∀ c : Nat, G e N (fun t => c * f t)
  | 0 => by simp only [Nat.zero_mul]; exact G.zero
  | c+1 => by
    have : (fun t => (c+1) * f t) = Ad (fun t => c * f t) f := by
      funext t; simp only [Ad, Nat.succ_mul]
    rw [this]; exact G.add (G_smul h c) h

theorem G_shift {e N : Nat} {f : Sq} (h : G e N f) : G (e+2) N (Zs f) := by
  induction h with
  | zero =>
    have : Zs (fun _ => 0) = fun _ => 0 := by funext t; cases t <;> rfl
    rw [this]; exact G.zero
  | add _ _ a b => rw [Zs_Ad]; exact G.add a b
  | base j k h => rw [Z_Bs]; exact G.base _ _ (by omega)

theorem G_conv {e N e' N' : Nat} {f g : Sq} (hf : G e N f) (hg : G e' N' g) :
    G (e+e') (N+N') (conv f g) := by
  induction hf with
  | zero => rw [conv_0l]; exact G.zero
  | add _ _ a b => rw [conv_Al]; exact G.add a b
  | base j k h =>
    induction hg with
    | zero => rw [conv_0r]; exact G.zero
    | add _ _ a b => rw [conv_Ar]; exact G.add a b
    | base j' k' h' => rw [conv_Bs]; exact G.base _ _ (by omega)

/-! ## The sequences (h+1)^c - h^c -/

theorem En_Zs (f : Sq) : En (Zs f) = Ad (Zs (En f)) (Zs f) := by
  funext t; cases t with
  | zero => simp [En, Ad, Zs]
  | succ t => simp only [En, Ad, Zs, Nat.succ_mul]

theorem En_Ad (f g : Sq) : En (Ad f g) = Ad (En f) (En g) := by
  funext t; simp only [En, Ad, Nat.mul_add]

theorem En_Pl (f : Sq) : En (Pl f) = Ad (Pl (En f)) (Zs f) := by
  rw [Pl_eq, En_Ad, En_Zs, Pl_eq]; funext t; simp only [Ad]; omega

theorem En_Sm (f : Sq) : En (Sm f) = Ad (Sm (En f)) (Zs (Sm (Sm f))) := by
  funext t
  induction t with
  | zero => simp [En, Ad, Sm, sumTo, Zs]
  | succ t ih =>
    simp only [En, Ad] at ih ⊢
    have h1 : Sm f (t+1) = Sm f t + f (t+1) := rfl
    have h2 : Sm (En f) (t+1) = Sm (En f) t + (t+1) * f (t+1) := rfl
    have h3 : Zs (Sm (Sm f)) (t+1) = Zs (Sm (Sm f)) t + Sm f t := by
      cases t with
      | zero => simp [Zs, Sm, sumTo]
      | succ t => rfl
    rw [h1, h3, h2, Nat.mul_add, Nat.succ_mul, ih]; omega

theorem En_Bs (j k N : Nat) : ∀ t, En (Bs j k N) t =
    j * Bs j k N t + k * Bs (j+1) (k-1) N t + N * Bs (j+1) k (N+1) t := by
  induction j with
  | succ j ih =>
    intro t
    rw [← Z_Bs, En_Zs, ← Z_Bs (j+1), ← Z_Bs (j+1)]
    cases t with
    | zero => simp [Ad, Zs]
    | succ t => simp only [Ad, Zs, ih t, Nat.succ_mul]; omega
  | zero =>
    induction k with
    | succ k ih =>
      intro t
      rw [← P_Bs, En_Pl]
      have e1 : Pl (En (Bs 0 k N)) t
          = 0 * Pl (Bs 0 k N) t + k * Pl (Bs 1 (k-1) N) t + N * Pl (Bs 1 k (N+1)) t := by
        cases t with
        | zero => simp only [Pl, Zs, ih 0, Nat.add_zero]
        | succ t => simp only [Pl, Zs, ih (t+1), ih t, Nat.mul_add, Nat.zero_add]; omega
      simp only [Ad, e1, P_Bs, Z_Bs]
      cases k with
      | zero => simp; omega
      | succ k =>
        have : k + 1 - 1 + 1 = k + 1 := by omega
        have h2 : k + 1 + 1 - 1 = k + 1 := by omega
        simp only [this, h2, Nat.succ_mul, Nat.zero_add]; omega
    | zero =>
      induction N with
      | zero =>
        intro t
        cases t with
        | zero => simp [En]
        | succ t => simp [En, Bs, Nat.repeat, dl]
      | succ N ih =>
        intro t
        rw [← S_Bs 0 0 N, En_Sm]
        have e1 : Sm (En (Bs 0 0 N)) t = N * Sm (Bs 1 0 (N+1)) t := by
          induction t with
          | zero => have := ih 0; simp only [Sm, sumTo] at *; rw [this]; simp
          | succ t iht =>
            have := ih (t+1)
            simp only [Sm, sumTo] at *; rw [this, iht, Nat.mul_add]; simp
        simp only [Ad, e1, S_Bs, Z_Bs, Nat.succ_mul, Nat.zero_mul, Nat.zero_add]

def Tp (f : Sq) : Sq := fun h => (h+1) * f h + Zs (Sm f) h

theorem Tp_Ad (f g : Sq) : Tp (Ad f g) = Ad (Tp f) (Tp g) := by
  funext t
  have h : ∀ f, Tp f t = t * f t + f t + Zs (Sm f) t := fun f => by simp only [Tp, Nat.succ_mul]
  simp only [h, Ad]; rw [Sm_Ad, Zs_Ad]; simp only [Ad, Nat.mul_add]; omega

theorem Tp_Bs (j k N : Nat) (hN : N = 2*j+k+1) :
    Tp (Bs j k N) = Ad (fun t => (j+1) * Bs j (k+1) (N+1) t) (fun t => (2*k) * Bs (j+1) (k-1) (N+1) t) := by
  funext t
  have hE : t * Bs j k N t = _ := En_Bs j k N t
  have hS : ∀ j k t, Bs j k (N+1) t = Bs (j+1) k (N+1) t + Bs j k N t := by
    intro j k t
    have := congrFun (Sm_eq (Bs j k N)) t
    simpa only [S_Bs, Z_Bs, Ad] using this
  have hP : ∀ j k N t, Bs j (k+1) N t = Bs j k N t + Bs (j+1) k N t := by
    intro j k N t
    have := congrFun (Pl_eq (Bs j k N)) t
    simpa only [P_Bs, Z_Bs, Ad] using this
  simp only [Tp, Ad, S_Bs, Z_Bs, Nat.succ_mul, hE]
  have a1 := hS j k t
  have a2 := hP j k (N+1) t
  cases k with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at *
    rw [a2, a1]
    generalize Bs (j+1) 0 (N+1) t = a at *
    generalize Bs j 0 N t = b at *
    have : N * a = j * a + j * a + a := by rw [hN]; simp only [Nat.add_mul, Nat.one_mul]; rw [Nat.two_mul, Nat.add_mul]
    rw [this]; simp only [Nat.mul_add]; omega
  | succ k =>
    have hk : k + 1 - 1 = k := by omega
    rw [hk]
    have a3 := hS (j+1) k t
    have a4 := hP (j+1) k (N+1) t
    rw [a2, a1, a4, a3]
    generalize Bs (j+1+1) k (N+1) t = a at *
    generalize Bs (j+1) k N t = b at *
    generalize Bs j (k+1) N t = c at *
    have hN' : N = j + j + k + 2 := by omega
    have : ∀ x, N * x = j * x + j * x + k * x + 2 * x := by
      intro x; rw [hN']; simp only [Nat.add_mul]
    have h2 : ∀ x, 2 * (k+1) * x = k * x + k * x + 2 * x := by
      intro x; have : 2 * (k+1) = k + k + 2 := by omega
      rw [this]; simp only [Nat.add_mul]
    simp only [this, h2, Nat.mul_add, Nat.add_mul]; omega

theorem G_Tp {e : Nat} {f : Sq} (h : G e (e+1) f) : G (e+1) (e+2) (Tp f) := by
  induction h with
  | zero =>
    have : Tp (fun _ => 0) = fun _ => 0 := by
      funext t; cases t with
      | zero => simp [Tp, Zs]
      | succ t => simp [Tp, Zs, Sm, sumTo_zero]
    rw [this]; exact G.zero
  | add _ _ a b => rw [Tp_Ad]; exact G.add a b
  | base j k h =>
    rw [Tp_Bs j k (e+1) (by omega)]
    refine G.add (G_smul (G.base j (k+1) (by omega)) _) ?_
    cases k with
    | zero => simp only [Nat.mul_zero, Nat.zero_mul]; exact G.zero
    | succ k => exact G_smul (G.base _ _ (by omega)) _

def Wf (c : Nat) : Sq := fun h => (h+1)^c - h^c

theorem Wf_add (c h : Nat) : Wf c h + h^c = (h+1)^c := by
  have : h^c ≤ (h+1)^c := Nat.pow_le_pow_left (by omega) c
  simp only [Wf]; omega

theorem Wf_succ (c : Nat) : Wf (c+2) = Tp (Wf (c+1)) := by
  have hz : ∀ h, Zs (Sm (Wf (c+1))) h = h^(c+1) := by
    intro h
    induction h with
    | zero => simp [Zs]
    | succ h ih =>
      have := Wf_add (c+1) h
      cases h with
      | zero => simp [Zs, Sm, sumTo, Wf]
      | succ h =>
        have e : Zs (Sm (Wf (c+1))) (h+1+1) = Zs (Sm (Wf (c+1))) (h+1) + Wf (c+1) (h+1) := rfl
        rw [e, ih]; omega
  funext h
  simp only [Tp, hz]
  have h1 := Wf_add (c+1) h
  have h2 := Wf_add (c+2) h
  have e1 : (h+1)^(c+2) = (h+1) * (h+1)^(c+1) := by rw [Nat.pow_succ (n := h+1) (m := c+1), Nat.mul_comm]
  have e2 : h^(c+2) = h * h^(c+1) := by rw [Nat.pow_succ (n := h) (m := c+1), Nat.mul_comm]
  rw [e1, e2, ← h1, Nat.mul_add] at h2
  have e3 : (h+1) * h^(c+1) = h * h^(c+1) + h^(c+1) := Nat.succ_mul _ _
  omega

theorem G_Wf : ∀ c, G c (c+1) (Wf (c+1))
  | 0 => by
    have : Wf (0+1) = Bs 0 0 1 := by
      funext h
      show (h+1)^1 - h^1 = sumTo dl h
      have : ∀ h, sumTo dl h = 1 := by
        intro h; induction h with
        | zero => rfl
        | succ h ih => simp only [sumTo, ih, dl]
      rw [this]; simp
    rw [this]; exact G.base 0 0 rfl
  | c+1 => by rw [Wf_succ]; exact G_Tp (G_Wf c)

end SEP

namespace SEP
open Classical

/-! ## Finite cardinalities -/

def Cnt {α : Type} (P : α → Prop) (n : Nat) : Prop :=
  ∃ l : List α, l.Nodup ∧ (∀ x, x ∈ l ↔ P x) ∧ l.length = n

theorem cnt_congr {α : Type} {P Q : α → Prop} {n : Nat} (h : ∀ x, P x ↔ Q x) : Cnt P n → Cnt Q n
  | ⟨l, a, b, c⟩ => ⟨l, a, fun x => (b x).trans (h x), c⟩

theorem cnt_uniq {α : Type} {P : α → Prop} {n m : Nat} : Cnt P n → Cnt P m → n = m
  | ⟨l, a, b, c⟩, ⟨l', a', b', c'⟩ => by
    have : l.Perm l' := (List.perm_ext_iff_of_nodup a a').2 (fun x => (b x).trans (b' x).symm)
    rw [← c, ← c']; exact this.length_eq

theorem cnt_bij {α β : Type} {P : α → Prop} {Q : β → Prop} {n : Nat} (f : α → β)
    (hm : ∀ x, P x → Q (f x)) (hi : ∀ x y, P x → P y → f x = f y → x = y)
    (hs : ∀ y, Q y → ∃ x, P x ∧ f x = y) : Cnt P n → Cnt Q n
  | ⟨l, a, b, c⟩ => by
    refine ⟨l.map f, ?_, ?_, by simpa using c⟩
    · unfold List.Nodup at *
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ a
      intro x y hx hy hne he
      exact hne (hi x y ((b x).1 hx) ((b y).1 hy) he)
    · intro y
      rw [List.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hm x ((b x).1 hx)
      · intro hy
        obtain ⟨x, hx, e⟩ := hs y hy
        exact ⟨x, (b x).2 hx, e⟩

theorem cnt_empty {α : Type} {P : α → Prop} (h : ∀ x, ¬ P x) : Cnt P 0 :=
  ⟨[], List.nodup_nil, fun x => by simp [h x], rfl⟩

theorem cnt_or {α : Type} {P Q : α → Prop} {n m : Nat} (hd : ∀ x, P x → Q x → False) :
    Cnt P n → Cnt Q m → Cnt (fun x => P x ∨ Q x) (n+m)
  | ⟨l, a, b, c⟩, ⟨l', a', b', c'⟩ => by
    refine ⟨l ++ l', ?_, ?_, by simp [c, c']⟩
    · rw [List.nodup_append]
      refine ⟨a, a', ?_⟩
      intro x hx y hy he; subst he
      exact hd x ((b x).1 hx) ((b' x).1 hy)
    · intro x; rw [List.mem_append, b, b']

theorem cnt_filter {α : Type} {P : α → Prop} {n : Nat} (R : α → Prop) :
    Cnt P n → ∃ m, Cnt (fun x => P x ∧ R x) m
  | ⟨l, a, b, _⟩ =>
    ⟨_, l.filter (fun x => decide (R x)), List.Pairwise.filter _ a,
      fun x => by simp [List.mem_filter, b], rfl⟩

theorem cnt_list {α : Type} {l : List α} (h : l.Nodup) : Cnt (fun x => x ∈ l) l.length :=
  ⟨l, h, fun _ => Iff.rfl, rfl⟩

/-- sigma over a list of indices -/
theorem cnt_sigma {ι α : Type} (F : ι → α → Prop) (c : ι → Nat) (hF : ∀ i, Cnt (F i) (c i)) :
    ∀ I : List ι, I.Nodup → Cnt (fun y : ι × α => y.1 ∈ I ∧ F y.1 y.2) ((I.map c).sum)
  | [], _ => cnt_empty (fun x h => by simp at h)
  | i :: I, h => by
    have h' := List.nodup_cons.1 h
    have ih := cnt_sigma F c hF I h'.2
    have h1 : Cnt (fun y : ι × α => y.1 = i ∧ F y.1 y.2) (c i) := by
      refine cnt_bij (fun a => (i, a)) ?_ ?_ ?_ (hF i)
      · intro a ha; exact ⟨rfl, ha⟩
      · intro a b _ _ e; exact (Prod.mk.inj e).2
      · rintro ⟨j, a⟩ ⟨e, ha⟩; simp only at e ha; subst e; exact ⟨a, ha, rfl⟩
    have := cnt_or (fun x (a : x.1 = i ∧ F x.1 x.2) (b : x.1 ∈ I ∧ F x.1 x.2) => h'.1 (a.1 ▸ b.1)) h1 ih
    simp only [List.map_cons, List.sum_cons]
    refine cnt_congr ?_ this
    intro x; simp only [List.mem_cons]
    constructor
    · rintro (⟨a, b⟩ | ⟨a, b⟩)
      · exact ⟨Or.inl a, b⟩
      · exact ⟨Or.inr a, b⟩
    · rintro ⟨a | a, b⟩
      · exact Or.inl ⟨a, b⟩
      · exact Or.inr ⟨a, b⟩

theorem cnt_prod {α β : Type} {P : α → Prop} {Q : β → Prop} {n m : Nat} (hP : Cnt P n) (hQ : Cnt Q m) :
    Cnt (fun y : α × β => P y.1 ∧ Q y.2) (n*m) := by
  obtain ⟨l, a, b, c⟩ := hP
  have := cnt_sigma (fun (_ : α) => Q) (fun _ => m) (fun _ => hQ) l a
  have e : ∀ l : List α, (l.map (fun _ => m)).sum = l.length * m := by
    intro l; induction l with
    | nil => simp
    | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul]; omega
  rw [e, c] at this
  exact cnt_congr (fun x => by rw [b]) this

/-! ## Families whose generating function lies in the cone -/

def Gp {α : Type} (e N : Nat) (P : Nat → α → Prop) : Prop :=
  ∃ f, G e N f ∧ ∀ t, Cnt (P t) (f t)

theorem gp_map {α β : Type} {e N : Nat} {P : Nat → α → Prop} {Q : Nat → β → Prop} (f : Nat → α → β)
    (hm : ∀ t x, P t x → Q t (f t x)) (hi : ∀ t x y, P t x → P t y → f t x = f t y → x = y)
    (hs : ∀ t y, Q t y → ∃ x, P t x ∧ f t x = y) : Gp e N P → Gp e N Q
  | ⟨g, a, b⟩ => ⟨g, a, fun t => cnt_bij (f t) (hm t) (hi t) (hs t) (b t)⟩

theorem gp_shift {α : Type} {e N : Nat} {P : Nat → α → Prop} :
    Gp e N P → Gp (e+2) N (fun t x => ∃ s, t = s+1 ∧ P s x)
  | ⟨f, a, b⟩ => ⟨Zs f, G_shift a, fun t => by
      cases t with
      | zero => exact cnt_empty (fun x h => by obtain ⟨s, h, _⟩ := h; omega)
      | succ t =>
        refine cnt_congr ?_ (b t)
        intro x; constructor
        · intro h; exact ⟨t, rfl, h⟩
        · rintro ⟨s, h, hp⟩; have : t = s := by omega
          subst this; exact hp⟩

theorem gp_conv {α β : Type} {e N e' N' : Nat} {P : Nat → α → Prop} {Q : Nat → β → Prop} :
    Gp e N P → Gp e' N' Q → Gp (e+e') (N+N')
      (fun t (y : Nat × (α × β)) => y.1 ≤ t ∧ P y.1 y.2.1 ∧ Q (t - y.1) y.2.2)
  | ⟨f, a, b⟩, ⟨g, a', b'⟩ => ⟨conv f g, G_conv a a', fun t => by
      have key : ∀ s, Cnt (fun (y : Nat × (α × β)) => y.1 ≤ s ∧ P y.1 y.2.1 ∧ Q (t - y.1) y.2.2)
          (sumTo (fun k => f k * g (t-k)) s) := by
        have layer : ∀ k, Cnt (fun (y : Nat × (α × β)) => y.1 = k ∧ P y.1 y.2.1 ∧ Q (t - y.1) y.2.2)
            (f k * g (t-k)) := by
          intro k
          refine cnt_bij (fun p => (k, p)) ?_ ?_ ?_ (cnt_prod (b k) (b' (t-k)))
          · intro x hx; exact ⟨rfl, hx⟩
          · intro x y _ _ h; exact (Prod.mk.inj h).2
          · rintro ⟨j, x⟩ ⟨h, hx⟩; simp only at h hx; subst h; exact ⟨x, hx, rfl⟩
        intro s
        induction s with
        | zero => exact cnt_congr (fun x => by rw [Nat.le_zero]) (layer 0)
        | succ s ih =>
          refine cnt_congr ?_ (cnt_or ?_ ih (layer (s+1)))
          · intro x; constructor
            · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
              · exact ⟨by omega, h'⟩
              · exact ⟨by omega, h'⟩
            · rintro ⟨h, h'⟩
              by_cases hh : x.1 ≤ s
              · exact Or.inl ⟨hh, h'⟩
              · exact Or.inr ⟨by omega, h'⟩
          · intro x h h'; have := h.1; have := h'.1; omega
      exact key t⟩

theorem gp_sigma {ι α : Type} {e N : Nat} (I : ι → Prop) (k : Nat) (hI : Cnt I k) (F : ι → Nat → α → Prop)
    (hF : ∀ i, I i → Gp e N (F i)) : Gp e N (fun t (y : ι × α) => I y.1 ∧ F y.1 t y.2) := by
  have hF' : ∀ i, ∃ f, G e N f ∧ (I i → ∀ t, Cnt (F i t) (f t)) := by
    intro i
    by_cases h : I i
    · obtain ⟨f, a, b⟩ := hF i h; exact ⟨f, a, fun _ => b⟩
    · exact ⟨_, G.zero, fun h' => absurd h' h⟩
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice hF'
  obtain ⟨l, a, b, c⟩ := hI
  refine ⟨fun t => (l.map (fun i => g i t)).sum, ?_, ?_⟩
  · clear a b c
    induction l with
    | nil => exact G.zero
    | cons i l ih =>
      have : (fun t => ((i :: l).map (fun i => g i t)).sum) = Ad (g i) (fun t => (l.map (fun i => g i t)).sum) := by
        funext t; simp [Ad]
      rw [this]; exact G.add (hg i).1 ih
  · intro t
    have := cnt_sigma (fun i x => I i ∧ F i t x) (fun i => if I i then g i t else 0) (by
      intro i; by_cases h : I i
      · simp only [h, if_true]; exact cnt_congr (fun x => by simp) ((hg i).2 h t)
      · simp only [h, if_false]; exact cnt_empty (fun x hx => hx.1)) l a
    have e : (l.map (fun i => if I i then g i t else 0)) = l.map (fun i => g i t) := by
      apply List.map_congr_left; intro i hi; simp [(b i).1 hi]
    rw [e] at this
    refine cnt_congr ?_ this
    intro x; rw [b]; constructor
    · rintro ⟨h, _, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨h, h, h'⟩

/-! ## Functions on `Fin n` -/

def pr : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 1
  | n+1, c => c 0 * pr n (fun i => c i.succ)

def sz : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n+1, U => (if U 0 then 1 else 0) + sz n (fun i => U i.succ)

theorem cnt_pi : ∀ (n : Nat) (A : Fin n → Int → Prop) (c : Fin n → Nat), (∀ i, Cnt (A i) (c i)) →
    Cnt (fun x : Fin n → Int => ∀ i, A i (x i)) (pr n c)
  | 0, A, c, _ => ⟨[fun i => i.elim0], by simp, fun x => by
      simp only [List.mem_singleton]
      constructor
      · intro _ i; exact i.elim0
      · intro _; funext i; exact i.elim0, rfl⟩
  | n+1, A, c, h => by
    have ih := cnt_pi n (fun i => A i.succ) (fun i => c i.succ) (fun i => h i.succ)
    refine cnt_bij (fun p : Int × (Fin n → Int) => (fun i => Fin.cases p.1 p.2 i : Fin (n+1) → Int)) ?_ ?_ ?_
      (cnt_prod (h 0) ih)
    · rintro ⟨a, x⟩ ⟨ha, hx⟩ i
      refine Fin.cases ?_ ?_ i
      · exact ha
      · intro j; exact hx j
    · rintro ⟨a, x⟩ ⟨b, y⟩ _ _ e
      have h0 := congrFun e 0
      have h1 : x = y := by funext j; exact congrFun e j.succ
      simp only [Fin.cases_zero] at h0
      rw [h0, h1]
    · intro y hy
      refine ⟨(y 0, fun i => y i.succ), ⟨hy 0, fun i => hy i.succ⟩, ?_⟩
      funext i; refine Fin.cases ?_ ?_ i
      · rfl
      · intro j; rfl

theorem cnt_range (P : Int → Prop) (f : Nat → Int) (n : Nat) (hf : ∀ i j, f i = f j → i = j)
    (h : ∀ x, P x ↔ ∃ i, i < n ∧ f i = x) : Cnt P n := by
  refine cnt_bij f ?_ (fun x y _ _ e => hf x y e) ?_ (⟨List.range n, List.nodup_range, fun x => List.mem_range, by simp⟩ : Cnt (fun i => i < n) n)
  · intro i hi; exact (h _).2 ⟨i, hi, rfl⟩
  · intro y hy; exact (h y).1 hy

theorem pr_sz (a : Nat) : ∀ n (U : Fin n → Bool), pr n (fun i => if U i then a else 1) = a ^ sz n U
  | 0, _ => rfl
  | n+1, U => by
    simp only [pr, sz]
    rw [pr_sz a n (fun i => U i.succ)]
    by_cases h : U 0
    · simp only [h, if_true]; rw [Nat.pow_add, Nat.pow_one]
    · simp [h]

/-- box: even values `0 ≤ p i ≤ 2h` on `U`, zero outside -/
def Bx {n : Nat} (U : Fin n → Bool) (h : Nat) (p : Fin n → Int) : Prop :=
  ∀ i, (U i = true → 0 ≤ p i ∧ p i ≤ 2*h ∧ p i % 2 = 0) ∧ (U i = false → p i = 0)

theorem cnt_Bx {n : Nat} (U : Fin n → Bool) (h : Nat) : Cnt (Bx U h) ((h+1)^sz n U) := by
  rw [← pr_sz]
  refine cnt_pi n (fun i x => (U i = true → 0 ≤ x ∧ x ≤ 2*h ∧ x % 2 = 0) ∧ (U i = false → x = 0)) _ ?_
  intro i
  cases hU : U i with
  | true =>
    refine cnt_range _ (fun k => 2*(k:Int)) (h+1) (fun i j e => by omega) ?_
    intro x; simp only [true_implies, Bool.true_eq_false, false_implies, and_true]
    constructor
    · intro hx; exact ⟨(x/2).toNat, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩; omega
  | false =>
    refine cnt_range _ (fun k => (k:Int)) 1 (fun i j e => by omega) ?_
    intro x; simp only [Bool.false_eq_true, false_implies, true_and, true_implies]
    constructor
    · intro hx; exact ⟨0, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩; omega

/-- box with minimum 0 attained -/
def W {n : Nat} (U : Fin n → Bool) (h : Nat) (p : Fin n → Int) : Prop :=
  Bx U h p ∧ ∃ i, U i = true ∧ p i = 0

theorem sz_pos : ∀ {n : Nat} {U : Fin n → Bool} {i : Fin n}, U i = true → 1 ≤ sz n U
  | 0, _, i, _ => i.elim0
  | n+1, U, i, h => by
    simp only [sz]
    revert h; refine Fin.cases ?_ ?_ i
    · intro h; simp [h]
    · intro j h; have := sz_pos (U := fun i => U i.succ) (i := j) h; omega

theorem gp_W {n : Nat} (U : Fin n → Bool) (c : Nat) (hc : sz n U = c+1) : Gp c (c+1) (W U) := by
  refine ⟨Wf (c+1), G_Wf c, ?_⟩
  intro h
  obtain ⟨a, ha⟩ := cnt_filter (fun p => ∃ i, U i = true ∧ p i = 0) (cnt_Bx U h)
  obtain ⟨b, hb⟩ := cnt_filter (fun p => ¬ ∃ i, U i = true ∧ p i = 0) (cnt_Bx U h)
  have hsum : a + b = (h+1)^(c+1) := by
    rw [← hc]
    refine cnt_uniq (cnt_congr ?_ (cnt_or ?_ ha hb)) (cnt_Bx U h)
    · intro x; constructor
      · rintro (h | h) <;> exact h.1
      · intro hx; by_cases h' : ∃ i, U i = true ∧ x i = 0
        · exact Or.inl ⟨hx, h'⟩
        · exact Or.inr ⟨hx, h'⟩
    · intro x h1 h2; exact h2.2 h1.2
  have hb' : b = h^(c+1) := by
    cases h with
    | zero =>
      rw [Nat.zero_pow (by omega)]
      refine cnt_uniq hb (cnt_empty ?_)
      rintro x ⟨hx, hn⟩
      have : ∃ i, U i = true := by
        apply Classical.byContradiction; intro hno
        have : ∀ n (U : Fin n → Bool), (¬ ∃ i, U i = true) → sz n U = 0 := by
          intro n; induction n with
          | zero => intro _ _; rfl
          | succ n ih =>
            intro U hU
            simp only [sz]
            rw [ih _ (fun ⟨i, hi⟩ => hU ⟨i.succ, hi⟩)]
            have : U 0 = false := by
              cases h : U 0 with
              | false => rfl
              | true => exact absurd ⟨0, h⟩ hU
            simp [this]
        rw [this n U hno] at hc; omega
      obtain ⟨i, hi⟩ := this
      have := (hx i).1 hi
      exact hn ⟨i, hi, by omega⟩
    | succ h =>
      rw [← hc]
      refine cnt_uniq hb (cnt_bij (fun p i => if U i then p i + 2 else 0) ?_ ?_ ?_ (cnt_Bx U h))
      · intro p hp
        refine ⟨?_, ?_⟩
        · intro i; have := hp i
          cases hU : U i with
          | true => have := this.1 hU; simp [hU]; omega
          | false => simp [hU]
        · rintro ⟨i, hi, h0⟩; have := (hp i).1 hi; simp only [hi, if_true] at h0; omega
      · intro p q hp hq e; funext i
        have e := congrFun e i
        cases hU : U i with
        | true => simp only [hU, if_true] at e; omega
        | false => rw [(hp i).2 hU, (hq i).2 hU]
      · rintro q ⟨hq, hn⟩
        refine ⟨fun i => if U i then q i - 2 else 0, ?_, ?_⟩
        · intro i; have := hq i
          cases hU : U i with
          | true =>
            have h1 := this.1 hU
            have : q i ≠ 0 := fun h0 => hn ⟨i, hU, h0⟩
            simp [hU]; omega
          | false => simp [hU]
        · funext i; cases hU : U i with
          | true => simp [hU]
          | false => simp [(hq i).2 hU]
  have : Wf (c+1) h = a := by have := Wf_add (c+1) h; omega
  rw [this]; exact ha

end SEP

namespace SEP
open Classical

theorem exists_min : ∀ {n : Nat} (f : Fin n → Int) (P : Fin n → Prop), (∃ i, P i) →
    ∃ i, P i ∧ ∀ j, P j → f i ≤ f j
  | 0, _, _, ⟨i, _⟩ => i.elim0
  | n+1, f, P, ⟨i, hi⟩ => by
    by_cases h : ∃ j : Fin n, P j.succ
    · obtain ⟨k, hk, hm⟩ := exists_min (fun j => f j.succ) (fun j => P j.succ) h
      by_cases h0 : P 0 ∧ f 0 ≤ f k.succ
      · refine ⟨0, h0.1, ?_⟩
        intro j; refine Fin.cases ?_ ?_ j
        · intro _; exact Int.le_refl _
        · intro j hj; exact Int.le_trans h0.2 (hm j hj)
      · refine ⟨k.succ, hk, ?_⟩
        intro j; refine Fin.cases ?_ ?_ j
        · intro hp
          have : ¬ f 0 ≤ f k.succ := fun h => h0 ⟨hp, h⟩
          omega
        · intro j hj; exact hm j hj
    · have h0 : P 0 := by
        revert hi; refine Fin.cases ?_ ?_ i
        · exact id
        · intro j hj; exact absurd ⟨j, hj⟩ h
      refine ⟨0, h0, ?_⟩
      intro j; refine Fin.cases ?_ ?_ j
      · intro _; exact Int.le_refl _
      · intro j hj; exact absurd ⟨j, hj⟩ h

/-- Points `p` on `U` in the window `[0, 2t]`, with prescribed parities `o`, minimum 0, last block even,
and the order relations `R` between points of opposite parity. -/
def Qf {n : Nat} (U o : Fin n → Bool) (R : Fin n → Fin n → Prop) (t : Nat) (p : Fin n → Int) : Prop :=
  (∀ i, U i = false → p i = 0) ∧
  (∀ i, U i = true → 0 ≤ p i ∧ p i ≤ 2*t ∧ p i % 2 = if o i = true then 1 else 0) ∧
  (∃ i, U i = true ∧ p i = 0) ∧
  (∀ i, U i = true → o i = true → ∃ j, U j = true ∧ o j = false ∧ p i < p j) ∧
  (∀ i j, U i = true → U j = true → o i ≠ o j → R i j → p j < p i)

def Uc {n : Nat} (U : Fin n → Bool) (c : Fin n → Int) (k : Int) : Fin n → Bool :=
  fun i => U i && decide (c i = k)

theorem Uc_t {n : Nat} {U : Fin n → Bool} {c : Fin n → Int} {k : Int} {i : Fin n} :
    Uc U c k i = true ↔ U i = true ∧ c i = k := by simp [Uc]

theorem Uc_f {n : Nat} {U : Fin n → Bool} {c : Fin n → Int} {k : Int} {i : Fin n} :
    Uc U c k i = false ↔ ¬ (U i = true ∧ c i = k) := by
  rw [← Uc_t]; cases Uc U c k i <;> simp

theorem sz_split : ∀ {n : Nat} (U : Fin n → Bool) (c : Fin n → Int), (∀ i, c i = 0 ∨ c i = 1 ∨ c i = 2) →
    sz n U = sz n (Uc U c 0) + sz n (Uc U c 1) + sz n (Uc U c 2)
  | 0, _, _, _ => rfl
  | n+1, U, c, h => by
    have ih := sz_split (fun i => U i.succ) (fun i => c i.succ) (fun i => h i.succ)
    simp only [sz]
    have e : ∀ k, (fun i : Fin n => Uc U c k i.succ) = Uc (fun i => U i.succ) (fun i => c i.succ) k := fun k => rfl
    rw [e, e, e, ih]
    have : (if U 0 = true then 1 else 0) = (if Uc U c 0 0 = true then 1 else 0) + (if Uc U c 1 0 = true then 1 else 0)
        + (if Uc U c 2 0 = true then 1 else 0) := by
      simp only [Uc]
      by_cases hU : U 0 = true
      · rcases h 0 with h | h | h <;> simp [h, hU]
      · simp [hU]
    omega

/-- valid labellings: 0 = first block, 1 = second block, 2 = the rest -/
def Vl {n : Nat} (U o : Fin n → Bool) (R : Fin n → Fin n → Prop) (c : Fin n → Int) : Prop :=
  (∀ i, c i = 0 ∨ c i = 1 ∨ c i = 2) ∧ (∀ i, U i = false → c i = 2) ∧
  (∃ i, U i = true ∧ c i = 0) ∧ (∃ i, U i = true ∧ c i = 1) ∧ (∃ i, U i = true ∧ c i = 2) ∧
  (∀ i, c i = 0 → o i = false) ∧ (∀ i, c i = 1 → o i = true) ∧
  (∀ i j, U i = true → U j = true → o i ≠ o j → R i j → c j ≤ c i)

theorem cnt_Vl {n : Nat} (U o : Fin n → Bool) (R : Fin n → Fin n → Prop) : ∃ k, Cnt (Vl U o R) k := by
  have h := cnt_pi n (fun _ x => x = 0 ∨ x = 1 ∨ x = 2) (fun _ => 3) (fun _ =>
    cnt_range _ (fun k => (k:Int)) 3 (fun i j e => by omega) (fun x => by
      constructor
      · intro hx; exact ⟨x.toNat, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega))
  obtain ⟨k, hk⟩ := cnt_filter (Vl U o R) h
  exact ⟨k, cnt_congr (fun x => ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩) hk⟩

abbrev Fn (n : Nat) := Fin n → Int
abbrev Tup (n : Nat) := Fn n × (Nat × ((Nat × (Fn n × Fn n)) × Fn n))

def TP {n : Nat} (U o : Fin n → Bool) (R : Fin n → Fin n → Prop) (c : Fn n) (t : Nat)
    (y : Nat × ((Nat × (Fn n × Fn n)) × Fn n)) : Prop :=
  ∃ t', t = t'+1 ∧ (y.1 ≤ t' ∧ (y.2.1.1 ≤ y.1 ∧ W (Uc U c 0) y.2.1.1 y.2.1.2.1 ∧
    W (Uc U c 1) (y.1 - y.2.1.1) y.2.1.2.2) ∧ Qf (Uc U c 2) o R (t' - y.1) y.2.2)

def gl {n : Nat} (U : Fin n → Bool) (y : Tup n) : Fn n := fun i =>
  if y.1 i = 0 then y.2.2.1.2.1 i
  else if y.1 i = 1 then y.2.2.1.2.2 i + 2*(y.2.2.1.1 : Int) + 1
  else if U i = true then y.2.2.2 i + 2*(y.2.1 : Int) + 2 else 0

/-- What a glued point looks like. -/
theorem gl_facts {n : Nat} {U o : Fin n → Bool} {R : Fin n → Fin n → Prop} {t : Nat} {y : Tup n}
    (hV : Vl U o R y.1) (hT : TP U o R y.1 t y.2) :
    ∃ (a b : Int), a = 2*(y.2.2.1.1 : Int) + 1 ∧ b = 2*(y.2.1 : Int) + 2 ∧ 1 ≤ a ∧ a < b ∧ b ≤ 2*t ∧
    (∀ i, U i = false → gl U y i = 0) ∧
    (∀ i, y.1 i = 0 → U i = true ∧ gl U y i = y.2.2.1.2.1 i ∧ 0 ≤ gl U y i ∧ gl U y i < a ∧ gl U y i % 2 = 0) ∧
    (∀ i, y.1 i = 1 → U i = true ∧ gl U y i = y.2.2.1.2.2 i + a ∧ a ≤ gl U y i ∧ gl U y i < b ∧ gl U y i % 2 = 1) ∧
    (∀ i, y.1 i = 2 → U i = true → gl U y i = y.2.2.2 i + b ∧ b ≤ gl U y i ∧ gl U y i ≤ 2*t ∧
      gl U y i % 2 = if o i = true then 1 else 0) ∧
    (∃ i, y.1 i = 0 ∧ gl U y i = 0) ∧ (∃ i, y.1 i = 1 ∧ gl U y i = a) ∧
    (∃ i, U i = true ∧ y.1 i = 2 ∧ gl U y i = b) ∧
    (∀ i, U i = true → y.1 i = 2 → o i = true → ∃ j, U j = true ∧ y.1 j = 2 ∧ o j = false ∧ gl U y i < gl U y j) ∧
    (∀ i j, U i = true → U j = true → y.1 i = 2 → y.1 j = 2 → o i ≠ o j → R i j → gl U y j < gl U y i) := by
  obtain ⟨c, s, ⟨h1, p1, p2⟩, p3⟩ := y
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := hV
  obtain ⟨t', rfl, hs, ⟨hh, ⟨b1, m1⟩, ⟨b2, m2⟩⟩, q1, q2, q3, q4, q5⟩ := hT
  simp only at *
  have U01 : ∀ i, c i = 0 ∨ c i = 1 → U i = true := by
    intro i hi
    cases hU : U i with
    | true => rfl
    | false => have := v2 i hU; omega
  have g0 : ∀ i, c i = 0 → gl U (c, s, (h1, p1, p2), p3) i = p1 i := by
    intro i hi; simp [gl, hi]
  have g1 : ∀ i, c i = 1 → gl U (c, s, (h1, p1, p2), p3) i = p2 i + 2*(h1:Int) + 1 := by
    intro i hi; simp [gl, hi]
  have g2 : ∀ i, c i = 2 → U i = true → gl U (c, s, (h1, p1, p2), p3) i = p3 i + 2*(s:Int) + 2 := by
    intro i hi hU; simp [gl, hi, hU]
  refine ⟨2*(h1:Int)+1, 2*(s:Int)+2, rfl, rfl, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hU; simp [gl, v2 i hU, hU]
  · intro i hi
    have hU := U01 i (Or.inl hi)
    have := (b1 i).1 (Uc_t.2 ⟨hU, hi⟩)
    rw [g0 i hi]; exact ⟨hU, rfl, by omega, by omega, by omega⟩
  · intro i hi
    have hU := U01 i (Or.inr hi)
    have := (b2 i).1 (Uc_t.2 ⟨hU, hi⟩)
    rw [g1 i hi]; exact ⟨hU, by omega, by omega, by omega, by omega⟩
  · intro i hi hU
    have := q2 i (Uc_t.2 ⟨hU, hi⟩)
    rw [g2 i hi hU]
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [← this.2.2]; omega
  · obtain ⟨i, hi, h0⟩ := m1
    have := (Uc_t.1 hi).2
    exact ⟨i, this, by rw [g0 i this]; exact h0⟩
  · obtain ⟨i, hi, h0⟩ := m2
    have := (Uc_t.1 hi).2
    exact ⟨i, this, by rw [g1 i this]; omega⟩
  · obtain ⟨i, hi, h0⟩ := q3
    have := Uc_t.1 hi
    exact ⟨i, this.1, this.2, by rw [g2 i this.2 this.1]; omega⟩
  · intro i hU hi ho
    obtain ⟨j, hj, hoj, hl⟩ := q4 i (Uc_t.2 ⟨hU, hi⟩) ho
    have := Uc_t.1 hj
    exact ⟨j, this.1, this.2, hoj, by rw [g2 i hi hU, g2 j this.2 this.1]; omega⟩
  · intro i j hU hU' hi hj ho hR
    have := q5 i j (Uc_t.2 ⟨hU, hi⟩) (Uc_t.2 ⟨hU', hj⟩) ho hR
    rw [g2 i hi hU, g2 j hj hU']; omega

theorem gl_mem {n : Nat} {U o : Fin n → Bool} {R : Fin n → Fin n → Prop} {t : Nat} {y : Tup n}
    (hV : Vl U o R y.1) (hT : TP U o R y.1 t y.2) : Qf U o R t (gl U y) := by
  obtain ⟨a, b, _, _, ha, hab, hb, f0, f1, f2, f3, f4, f5, f6, f7, f8⟩ := gl_facts hV hT
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := hV
  refine ⟨f0, ?_, ?_, ?_, ?_⟩
  · intro i hU
    rcases v1 i with h | h | h
    · have := f1 i h; rw [v6 i h]; simp; omega
    · have := f2 i h; rw [v7 i h]; simp; omega
    · have := f3 i h hU; exact ⟨by omega, by omega, this.2.2.2⟩
  · obtain ⟨i, hi, h0⟩ := f4; exact ⟨i, (f1 i hi).1, h0⟩
  · intro i hU ho
    rcases v1 i with h | h | h
    · rw [v6 i h] at ho; exact absurd ho (by simp)
    · obtain ⟨j, hj, hc, e⟩ := f6
      have h3 := f3 j hc hj
      have h2 := f2 i h
      refine ⟨j, hj, ?_, by omega⟩
      cases hoj : o j with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨_, _, _, hh⟩ := h3
        rw [hoj, e] at hh; simp at hh
        obtain ⟨c, s, ⟨h1, p1, p2⟩, p3⟩ := y
        simp only at *; omega
    · obtain ⟨j, h1, _, h3, h4⟩ := f7 i hU h ho; exact ⟨j, h1, h3, h4⟩
  · intro i j hU hU' ho hR
    have hc := v8 i j hU hU' ho hR
    rcases v1 i with h | h | h <;> rcases v1 j with h' | h' | h'
    · rw [v6 i h, v6 j h'] at ho; exact absurd rfl ho
    · omega
    · omega
    · have := f1 j h'; have := f2 i h; omega
    · rw [v7 i h, v7 j h'] at ho; exact absurd rfl ho
    · omega
    · have := f1 j h'; have := f3 i h hU; omega
    · have := f2 j h'; have := f3 i h hU; omega
    · exact f8 i j hU hU' h h' ho hR

end SEP

namespace SEP
open Classical

theorem lab0 {n : Nat} {U o : Fin n → Bool} {R : Fin n → Fin n → Prop} {t : Nat} {y : Tup n}
    (hV : Vl U o R y.1) (hT : TP U o R y.1 t y.2) (i : Fin n) :
    y.1 i = 0 ↔ U i = true ∧ o i = false ∧ ∀ j, U j = true → o j = true → gl U y i < gl U y j := by
  obtain ⟨a, b, _, _, ha, hab, hb, f0, f1, f2, f3, f4, f5, f6, f7, f8⟩ := gl_facts hV hT
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := hV
  constructor
  · intro hi
    refine ⟨(f1 i hi).1, v6 i hi, ?_⟩
    intro j hj hoj
    have h1 := f1 i hi
    rcases v1 j with h | h | h
    · rw [v6 j h] at hoj; exact absurd hoj (by simp)
    · have := f2 j h; omega
    · have := f3 j h hj; omega
  · rintro ⟨hU, ho, hl⟩
    obtain ⟨j, hj, e⟩ := f5
    have := hl j (f2 j hj).1 (v7 j hj)
    rcases v1 i with h | h | h
    · exact h
    · have := f2 i h; omega
    · have := f3 i h hU; omega

theorem lab1 {n : Nat} {U o : Fin n → Bool} {R : Fin n → Fin n → Prop} {t : Nat} {y : Tup n}
    (hV : Vl U o R y.1) (hT : TP U o R y.1 t y.2) (i : Fin n) :
    y.1 i = 1 ↔ U i = true ∧ o i = true ∧
      ∀ j, U j = true → o j = false → y.1 j ≠ 0 → gl U y i < gl U y j := by
  obtain ⟨a, b, hea, heb, ha, hab, hb, f0, f1, f2, f3, f4, f5, f6, f7, f8⟩ := gl_facts hV hT
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := hV
  constructor
  · intro hi
    refine ⟨(f2 i hi).1, v7 i hi, ?_⟩
    intro j hj hoj hc
    have h1 := f2 i hi
    rcases v1 j with h | h | h
    · exact absurd h hc
    · rw [v7 j h] at hoj; exact absurd hoj (by simp)
    · have := f3 j h hj; omega
  · rintro ⟨hU, ho, hl⟩
    obtain ⟨j, hj, hc, e⟩ := f6
    have h3 := f3 j hc hj
    have hoj : o j = false := by
      cases hoj : o j with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨_, _, _, hh⟩ := h3
        rw [hoj, e] at hh; simp at hh; omega
    have := hl j hj hoj (by omega)
    rcases v1 i with h | h | h
    · rw [v6 i h] at ho; exact absurd ho (by simp)
    · exact h
    · have := f3 i h hU; omega

theorem gl_inj {n : Nat} {U o : Fin n → Bool} {R : Fin n → Fin n → Prop} {t : Nat} {y y' : Tup n}
    (hV : Vl U o R y.1) (hT : TP U o R y.1 t y.2) (hV' : Vl U o R y'.1) (hT' : TP U o R y'.1 t y'.2)
    (e : gl U y = gl U y') : y = y' := by
  have k0 : ∀ i, y.1 i = 0 ↔ y'.1 i = 0 := by
    intro i; rw [lab0 hV hT, lab0 hV' hT', e]
  have k1 : ∀ i, y.1 i = 1 ↔ y'.1 i = 1 := by
    intro i; rw [lab1 hV hT, lab1 hV' hT', e]
    simp only [ne_eq, k0]
  have hc : y.1 = y'.1 := by
    funext i
    have a := k0 i; have b := k1 i
    have := hV.1 i; have := hV'.1 i; omega
  have F := gl_facts hV hT
  have F' := gl_facts hV' hT'
  obtain ⟨c, s, ⟨h1, p1, p2⟩, p3⟩ := y
  obtain ⟨c', s', ⟨h1', p1', p2'⟩, p3'⟩ := y'
  simp only at hc; subst hc
  obtain ⟨_, _, _, ⟨_, ⟨b1, _⟩, ⟨b2, _⟩⟩, q1, _⟩ := hT
  obtain ⟨_, _, _, ⟨_, ⟨b1', _⟩, ⟨b2', _⟩⟩, q1', _⟩ := hT'
  rw [← e] at F'
  obtain ⟨a, b, hea, heb, ha, hab, hb, f0, f1, f2, f3, f4, f5, f6, f7, f8⟩ := F
  obtain ⟨a', b', hea', heb', ha', hab', hb', f0', f1', f2', f3', f4', f5', f6', f7', f8'⟩ := F'
  simp only at *
  have haa : a = a' := by
    obtain ⟨i, hi, e1⟩ := f5
    obtain ⟨j, hj, e2⟩ := f5'
    have := f2' i hi; have := f2 j hj; omega
  have hbb : b = b' := by
    obtain ⟨i, hU, hi, e1⟩ := f6
    obtain ⟨j, hU', hj, e2⟩ := f6'
    have := f3' i hi hU; have := f3 j hj hU'; omega
  have e1 : h1 = h1' := by omega
  have e2 : s = s' := by omega
  subst e1; subst e2
  have E1 : p1 = p1' := by
    funext i
    by_cases h : U i = true ∧ c i = 0
    · have := f1 i h.2; have := f1' i h.2; omega
    · rw [(b1 i).2 (Uc_f.2 h), (b1' i).2 (Uc_f.2 h)]
  have E2 : p2 = p2' := by
    funext i
    by_cases h : U i = true ∧ c i = 1
    · have := f2 i h.2; have := f2' i h.2; omega
    · rw [(b2 i).2 (Uc_f.2 h), (b2' i).2 (Uc_f.2 h)]
  have E3 : p3 = p3' := by
    funext i
    by_cases h : U i = true ∧ c i = 2
    · have := f3 i h.2 h.1; have := f3' i h.2 h.1; omega
    · rw [q1 i (Uc_f.2 h), q1' i (Uc_f.2 h)]
  rw [E1, E2, E3]

theorem gl_surj {n : Nat} {U o : Fin n → Bool} {R : Fin n → Fin n → Prop} {t : Nat} {p : Fn n}
    (hodd : ∃ i, U i = true ∧ o i = true) (hQ : Qf U o R t p) :
    ∃ y : Tup n, (Vl U o R y.1 ∧ TP U o R y.1 t y.2) ∧ gl U y = p := by
  obtain ⟨q1, q2, ⟨i0, hi0, e0⟩, q4, q5⟩ := hQ
  obtain ⟨ia, ⟨hia, hoa⟩, hmina⟩ := exists_min p (fun i => U i = true ∧ o i = true) hodd
  have par : ∀ i, U i = true → (o i = true → p i % 2 = 1) ∧ (o i = false → p i % 2 = 0) := by
    intro i hU; have := (q2 i hU).2.2
    constructor
    · intro h; rw [h] at this; simpa using this
    · intro h; rw [h] at this; simpa using this
  have hev : ∃ i, U i = true ∧ o i = false ∧ p ia < p i := by
    obtain ⟨j, a, b, c⟩ := q4 ia hia hoa; exact ⟨j, a, b, c⟩
  obtain ⟨ib, ⟨hib, hob, hab⟩, hminb⟩ := exists_min p (fun i => U i = true ∧ o i = false ∧ p ia < p i) hev
  have ra := q2 ia hia
  have rb := q2 ib hib
  have pa := (par ia hia).1 hoa
  have pb := (par ib hib).2 hob
  have ho0 : o i0 = false := by
    cases h : o i0 with
    | false => rfl
    | true => have := (par i0 hi0).1 h; omega
  generalize ha : p ia = a at *
  generalize hb : p ib = b at *
  obtain ⟨h1, hh1⟩ : ∃ h1 : Nat, a = 2*(h1:Int)+1 := ⟨((a-1)/2).toNat, by omega⟩
  obtain ⟨s, hs⟩ : ∃ s : Nat, b = 2*(s:Int)+2 := ⟨((b-2)/2).toNat, by omega⟩
  obtain ⟨t', ht'⟩ : ∃ t', t = t'+1 := ⟨t-1, by omega⟩
  let c : Fn n := fun i => if U i = true ∧ o i = false ∧ p i < a then 0
    else if U i = true ∧ o i = true ∧ p i < b then 1 else 2
  have c0 : ∀ i, c i = 0 ↔ U i = true ∧ o i = false ∧ p i < a := by
    intro i; simp only [c]; split
    · rename_i h; simp [h]
    · rename_i h; split <;> simp [h]
  have c1 : ∀ i, c i = 1 ↔ U i = true ∧ o i = true ∧ p i < b := by
    intro i; simp only [c]; split
    · rename_i h; simp [h.2.1]
    · split
      · rename_i h; simp [h]
      · rename_i h; simp [h]
  have c012 : ∀ i, c i = 0 ∨ c i = 1 ∨ c i = 2 := by
    intro i; simp only [c]; split
    · simp
    · split <;> simp
  have c2 : ∀ i, U i = true → c i = 2 → b ≤ p i := by
    intro i hU hc
    cases ho : o i with
    | true =>
      have : ¬ c i = 1 := by omega
      rw [c1] at this
      have : ¬ p i < b := fun h => this ⟨hU, ho, h⟩
      omega
    | false =>
      have : ¬ c i = 0 := by omega
      rw [c0] at this
      have h1 : ¬ p i < a := fun h => this ⟨hU, ho, h⟩
      have h2 := (par i hU).2 ho
      exact hminb i ⟨hU, ho, by omega⟩
  have clt : ∀ i, c i = 2 ∨ c i ≤ 1 := by intro i; have := c012 i; omega
  have hV : Vl U o R c := by
    refine ⟨c012, ?_, ⟨i0, hi0, (c0 i0).2 ⟨hi0, ho0, by omega⟩⟩, ⟨ia, hia, (c1 ia).2 ⟨hia, hoa, by omega⟩⟩,
      ⟨ib, hib, ?_⟩, fun i h => ((c0 i).1 h).2.1, fun i h => ((c1 i).1 h).2.1, ?_⟩
    · intro i hU
      have h0 : ¬ c i = 0 := by rw [c0]; simp [hU]
      have h1 : ¬ c i = 1 := by rw [c1]; simp [hU]
      have := c012 i; omega
    · have h0 : ¬ c ib = 0 := by rw [c0]; intro h; omega
      have h1 : ¬ c ib = 1 := by rw [c1]; intro h; omega
      have := c012 ib; omega
    · intro i j hU hU' ho hR
      have hlt := q5 i j hU hU' ho hR
      rcases c012 i with h | h | h
      · exfalso
        have h0 := (c0 i).1 h
        have : o j = true := by
          cases hj : o j with
          | true => rfl
          | false => exact absurd (h0.2.1.trans hj.symm) ho
        have := hmina j ⟨hU', this⟩; omega
      · have h1 := (c1 i).1 h
        have : o j = false := by
          cases hj : o j with
          | false => rfl
          | true => exact absurd (h1.2.1.trans hj.symm) ho
        by_cases hja : p j < a
        · rw [(c0 j).2 ⟨hU', this, hja⟩]; omega
        · have h2 := (par j hU').2 this
          have := hminb j ⟨hU', this, by omega⟩; omega
      · have := c012 j; omega
  refine ⟨(c, s, ((h1, fun i => if c i = 0 then p i else 0, fun i => if c i = 1 then p i - a else 0),
    fun i => if U i = true ∧ c i = 2 then p i - b else 0)), ⟨hV, t', ht', (by show s ≤ t'; omega), ⟨by simp only; omega, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩,
      ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i; refine ⟨?_, ?_⟩
    · intro h; have h := Uc_t.1 h
      have h0 := (c0 i).1 h.2
      have := q2 i h.1; have := (par i h.1).2 h0.2.1
      simp only [h.2, if_true]; omega
    · intro h; have h := Uc_f.1 h
      have : ¬ c i = 0 := fun h' => h ⟨((c0 i).1 h').1, h'⟩
      simp [this]
  · have : c i0 = 0 := (c0 i0).2 ⟨hi0, ho0, by omega⟩
    exact ⟨i0, Uc_t.2 ⟨hi0, this⟩, by simp only [this, if_true]; exact e0⟩
  · intro i; refine ⟨?_, ?_⟩
    · intro h; have h := Uc_t.1 h
      have h0 := (c1 i).1 h.2
      have := hmina i ⟨h.1, h0.2.1⟩; have := (par i h.1).1 h0.2.1
      simp only [h.2, if_true]; omega
    · intro h; have h := Uc_f.1 h
      have : ¬ c i = 1 := fun h' => h ⟨((c1 i).1 h').1, h'⟩
      simp [this]
  · have : c ia = 1 := (c1 ia).2 ⟨hia, hoa, by omega⟩
    exact ⟨ia, Uc_t.2 ⟨hia, this⟩, by simp only [this, if_true]; omega⟩
  · intro i h; have h := Uc_f.1 h; simp [h]
  · intro i h; have h := Uc_t.1 h
    have h1 := c2 i h.1 h.2
    have h2 := q2 i h.1
    dsimp only
    rw [if_pos h]
    refine ⟨by omega, by omega, ?_⟩
    rw [← h2.2.2]; omega
  · have : c ib = 2 := by
      have h0 : ¬ c ib = 0 := by rw [c0]; intro h; omega
      have h1 : ¬ c ib = 1 := by rw [c1]; intro h; omega
      have := c012 ib; omega
    exact ⟨ib, Uc_t.2 ⟨hib, this⟩, by dsimp only; rw [if_pos ⟨hib, this⟩]; omega⟩
  · intro i h ho; have h := Uc_t.1 h
    obtain ⟨j, hj, hoj, hl⟩ := q4 i h.1 ho
    have h1 := c2 i h.1 h.2
    have hcj : c j = 2 := by
      have h0 : ¬ c j = 0 := by rw [c0]; intro h; omega
      have h1 : ¬ c j = 1 := by rw [c1]; intro h; omega
      have := c012 j; omega
    exact ⟨j, Uc_t.2 ⟨hj, hcj⟩, hoj, by dsimp only; rw [if_pos h, if_pos ⟨hj, hcj⟩]; omega⟩
  · intro i j h h' ho hR
    have h := Uc_t.1 h; have h' := Uc_t.1 h'
    have := q5 i j h.1 h'.1 ho hR
    dsimp only; rw [if_pos h, if_pos h']; omega
  · funext i
    show (if c i = 0 then _ else _) = _
    rcases c012 i with h | h | h
    · simp [h]
    · simp [h]; omega
    · cases hU : U i with
      | true => simp [h, hU]; omega
      | false => simp [h, hU, q1 i hU]

theorem gp_Qf : ∀ (N : Nat) {n : Nat} (U o : Fin n → Bool) (R : Fin n → Fin n → Prop), sz n U = N+1 →
    Gp N (N+1) (Qf U o R) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
  intro n U o R hN
  by_cases hodd : ∃ i, U i = true ∧ o i = true
  · obtain ⟨k, hk⟩ := cnt_Vl U o R
    have hg : ∀ c, Vl U o R c → Gp N (N+1) (TP U o R c) := by
      intro c hc
      have hs := sz_split U c hc.1
      obtain ⟨_, _, ⟨i, a, b⟩, ⟨i', a', b'⟩, ⟨i'', a'', b''⟩, _⟩ := hc
      have s0 := sz_pos (Uc_t.2 ⟨a, b⟩)
      have s1 := sz_pos (Uc_t.2 ⟨a', b'⟩)
      have s2 := sz_pos (Uc_t.2 ⟨a'', b''⟩)
      obtain ⟨n0, e0⟩ : ∃ m, sz n (Uc U c 0) = m+1 := ⟨_, (Nat.sub_add_cancel s0).symm⟩
      obtain ⟨n1, e1⟩ : ∃ m, sz n (Uc U c 1) = m+1 := ⟨_, (Nat.sub_add_cancel s1).symm⟩
      obtain ⟨n2, e2⟩ : ∃ m, sz n (Uc U c 2) = m+1 := ⟨_, (Nat.sub_add_cancel s2).symm⟩
      have G := gp_shift (gp_conv (gp_conv (gp_W _ n0 e0) (gp_W _ n1 e1)) (ih n2 (by omega) (Uc U c 2) o R e2))
      have x1 : n0 + n1 + n2 + 2 = N := by omega
      have x2 : n0 + 1 + (n1 + 1) + (n2 + 1) = N + 1 := by omega
      rw [x1, x2] at G
      exact G
    refine gp_map (fun _ => gl U) ?_ ?_ ?_ (gp_sigma (Vl U o R) k hk (fun c t y => TP U o R c t y) hg)
    · intro t y hy; exact gl_mem hy.1 hy.2
    · intro t y y' hy hy' e; exact gl_inj hy.1 hy.2 hy'.1 hy'.2 e
    · intro t p hp; exact gl_surj hodd hp
  · have ho : ∀ i, U i = true → o i = false := by
      intro i hU
      cases h : o i with
      | false => rfl
      | true => exact absurd ⟨i, hU, h⟩ hodd
    refine gp_map (fun _ x => x) ?_ (fun _ _ _ _ _ e => e) ?_ (gp_W U N hN)
    · rintro t p ⟨hb, hm⟩
      refine ⟨fun i => (hb i).2, ?_, hm, ?_, ?_⟩
      · intro i hU; have := (hb i).1 hU; rw [ho i hU]; simp; omega
      · intro i hU h; rw [ho i hU] at h; exact absurd h (by simp)
      · intro i j hU hU' h; rw [ho i hU, ho j hU'] at h; exact absurd rfl h
    · rintro t p ⟨q1, q2, q3, _, _⟩
      refine ⟨p, ⟨?_, q3⟩, rfl⟩
      intro i; refine ⟨?_, q1 i⟩
      intro hU; have := q2 i hU; rw [ho i hU] at this; simpa using this

end SEP

namespace SEP
open Classical

/-- lattice points of the t-th dilate, normalised by `x 0 = 0` -/
def L {d : Nat} (adj : Fin (d+1) → Fin (d+1) → Prop) (t : Nat) (x : Fn (d+1)) : Prop :=
  x 0 = 0 ∧ ∀ i j, adj i j → (x i - x j).natAbs ≤ t

theorem unif : ∀ {n : Nat} (P : Fin n → Nat → Prop), (∀ i a b, a ≤ b → P i a → P i b) →
    (∀ i, ∃ K, P i K) → ∃ K, ∀ i, P i K
  | 0, _, _, _ => ⟨0, fun i => i.elim0⟩
  | n+1, P, hm, h => by
    obtain ⟨K, hK⟩ := unif (fun i => P i.succ) (fun i => hm i.succ) (fun i => h i.succ)
    obtain ⟨K', hK'⟩ := h 0
    refine ⟨K + K', fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · exact hm 0 _ _ (by omega) hK'
    · intro j; exact hm _ _ _ (by omega) (hK j)

theorem cnt_L1 {d : Nat} (adj : Fin (d+1) → Fin (d+1) → Prop)
    (conn : ∀ S : Fin (d+1) → Prop, S 0 → (∀ i j, adj i j → (S i ↔ S j)) → ∀ i, S i) :
    ∃ k, Cnt (L adj 1) k := by
  have hb : ∀ i, ∃ K : Nat, ∀ m, L adj 1 m → (m i).natAbs ≤ K := by
    apply conn
    · exact ⟨0, fun m hm => by rw [hm.1]; simp⟩
    · intro i j hij; constructor
      · rintro ⟨K, hK⟩; exact ⟨K+1, fun m hm => by have := hK m hm; have := hm.2 i j hij; omega⟩
      · rintro ⟨K, hK⟩; exact ⟨K+1, fun m hm => by have := hK m hm; have := hm.2 i j hij; omega⟩
  obtain ⟨K, hK⟩ := unif (fun i K => ∀ m, L adj 1 m → (m i).natAbs ≤ K)
    (fun i a b hab h m hm => Nat.le_trans (h m hm) hab) hb
  have h := cnt_pi (d+1) (fun _ x => x.natAbs ≤ K) (fun _ => 2*K+1) (fun _ =>
    cnt_range _ (fun k => (k:Int) - K) (2*K+1) (fun i j e => by omega) (fun x => by
      constructor
      · intro hx; exact ⟨(x+K).toNat, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega))
  obtain ⟨k, hk⟩ := cnt_filter (L adj 1) h
  exact ⟨k, cnt_congr (fun x => ⟨fun h => h.2, fun h => ⟨fun i => hK i x h, h⟩⟩) hk⟩

theorem sz_all : ∀ n, sz n (fun _ => true) = n
  | 0 => rfl
  | n+1 => by simp only [sz]; rw [sz_all n]; simp; omega

def od {n : Nat} (m : Fn n) : Fin n → Bool := fun i => decide (m i % 2 = 1)

def Rl {d : Nat} (adj : Fin (d+1) → Fin (d+1) → Prop) (m : Fn (d+1)) (i j : Fin (d+1)) : Prop :=
  ((adj i j ∨ adj j i) ∧ m i = m j + 1) ∨ (m i % 2 = 1 ∧ j = 0)

abbrev AP {d : Nat} (adj : Fin (d+1) → Fin (d+1) → Prop) (m : Fn (d+1)) : Nat → Fn (d+1) → Prop :=
  Qf (fun _ => true) (od m) (Rl adj m)

theorem small {k t : Int} (c : Int) (_hc : 0 ≤ c) (ht : 0 ≤ t) (h1 : -((c+1)*(2*t+1)) < k*(2*t+1)) (h2 : k*(2*t+1) < (c+1)*(2*t+1)) :
    -c ≤ k ∧ k ≤ c := by
  constructor
  · have : -(c+1) < k := by
      apply Int.lt_of_mul_lt_mul_right (a := 2*t+1) _ (by omega)
      rw [Int.neg_mul]; exact h1
    omega
  · have : k < c+1 := Int.lt_of_mul_lt_mul_right (a := 2*t+1) h2 (by omega)
    omega

/-- what membership in `AP` says, in plain arithmetic -/
theorem AP_iff {d : Nat} {adj : Fin (d+1) → Fin (d+1) → Prop} {m : Fn (d+1)} (hm : L adj 1 m) {t : Nat} {p : Fn (d+1)} :
    AP adj m t p ↔ (∀ i, 0 ≤ p i ∧ p i ≤ 2*t ∧ p i % 2 = m i % 2) ∧ (∃ i, p i = 0) ∧
      (∀ i, m i % 2 = 1 → ∃ j, m j % 2 = 0 ∧ p i < p j) ∧
      (∀ i j, (adj i j ∨ adj j i) → m i = m j + 1 → p j < p i) ∧ (∀ i, m i % 2 = 1 → p 0 < p i) := by
  have od1 : ∀ i, od m i = true ↔ m i % 2 = 1 := fun i => by simp [od]
  have od0 : ∀ i, od m i = false ↔ m i % 2 = 0 := fun i => by simp [od]; omega
  have oda : ∀ i, (if od m i = true then (1:Int) else 0) = m i % 2 := by
    intro i; split
    · rename_i h; rw [(od1 i).1 h]
    · rename_i h; rw [od1] at h; omega
  have m0 := hm.1
  constructor
  · rintro ⟨_, q2, ⟨i, _, hi⟩, q4, q5⟩
    refine ⟨fun i => by have := q2 i rfl; rw [oda] at this; exact this, ⟨i, hi⟩, ?_, ?_, ?_⟩
    · intro i h; obtain ⟨j, _, a, b⟩ := q4 i rfl ((od1 i).2 h); exact ⟨j, (od0 j).1 a, b⟩
    · intro i j h e
      refine q5 i j rfl rfl ?_ (Or.inl ⟨h, e⟩)
      intro h'
      cases hh : od m i with
      | true => have a := (od1 i).1 hh; rw [h'] at hh; have b := (od1 j).1 hh; omega
      | false => have a := (od0 i).1 hh; rw [h'] at hh; have b := (od0 j).1 hh; omega
    · intro i h
      refine q5 i 0 rfl rfl ?_ (Or.inr ⟨h, rfl⟩)
      rw [(od1 i).2 h, (od0 0).2 (by rw [m0]; rfl)]; simp
  · rintro ⟨q2, ⟨i, hi⟩, q4, q5, q6⟩
    refine ⟨fun i h => by simp at h, fun i _ => by rw [oda]; exact q2 i, ⟨i, rfl, hi⟩, ?_, ?_⟩
    · intro i _ h; obtain ⟨j, a, b⟩ := q4 i ((od1 i).1 h); exact ⟨j, rfl, (od0 j).2 a, b⟩
    · rintro i j _ _ _ (⟨h, e⟩ | ⟨h, rfl⟩)
      · exact q5 i j h e
      · exact q6 i h

def ph {d : Nat} (t : Nat) (y : Fn (d+1) × Fn (d+1)) : Fn (d+1) :=
  fun i => (y.2 i - y.2 0 - y.1 i * (2*(t:Int)+1)) / 2

theorem ph_eq {d : Nat} {adj : Fin (d+1) → Fin (d+1) → Prop} {t : Nat} {m p : Fn (d+1)}
    (hm : L adj 1 m) (hp : AP adj m t p) (i : Fin (d+1)) :
    2 * ph t (m, p) i = p i - p 0 - m i * (2*(t:Int)+1) := by
  have h := ((AP_iff hm).1 hp).1
  have h0 := h 0; have hi := h i
  rw [hm.1] at h0
  have e : m i * (2*(t:Int)+1) = 2*(m i * t) + m i := by
    rw [Int.mul_add, Int.mul_one, Int.mul_left_comm]
  simp only [ph]; rw [e]; omega

theorem ph_mem {d : Nat} {adj : Fin (d+1) → Fin (d+1) → Prop} {t : Nat} {m p : Fn (d+1)}
    (hm : L adj 1 m) (hp : AP adj m t p) : L adj t (ph t (m, p)) := by
  have E := ph_eq hm hp
  obtain ⟨h1, _, _, h4, _⟩ := (AP_iff hm).1 hp
  constructor
  · have := E 0; rw [hm.1] at this; omega
  · intro i j hij
    have ei := E i; have ej := E j
    have hi := h1 i; have hj := h1 j
    have hd := hm.2 i j hij
    have : m i = m j ∨ m i = m j + 1 ∨ m j = m i + 1 := by omega
    rcases this with h | h | h
    · rw [h] at ei; omega
    · have := h4 i j (Or.inl hij) h
      rw [h, Int.add_mul, Int.one_mul] at ei; omega
    · have := h4 j i (Or.inr hij) h
      rw [h, Int.add_mul, Int.one_mul] at ej; omega

theorem ph_le {d : Nat} {adj : Fin (d+1) → Fin (d+1) → Prop} {t : Nat} {m p m' p' : Fn (d+1)}
    (hm : L adj 1 m) (hp : AP adj m t p) (hm' : L adj 1 m') (hp' : AP adj m' t p')
    (e : ph t (m, p) = ph t (m', p')) : p' 0 ≤ p 0 := by
  have E := ph_eq hm hp
  have E' := ph_eq hm' hp'
  rw [← e] at E'
  obtain ⟨h1, _, h3, _, _⟩ := (AP_iff hm).1 hp
  obtain ⟨h1', ⟨k, hk⟩, _, _, h5'⟩ := (AP_iff hm').1 hp'
  apply Classical.byContradiction; intro hlt
  have d0 := h1 0; have d0' := h1' 0
  -- lift of k in the first window
  have ek := E k; have ek' := E' k
  have bk := h1 k; have bk' := h1' k
  have s1 : (m k - m' k) * (2*(t:Int)+1) = p k - p 0 + p' 0 := by rw [Int.sub_mul]; omega
  have c1 : m k - m' k = 1 := by
    have a := small (k := m k - m' k - 1) (t := t) 0 (by omega) (by omega)
      (by rw [Int.sub_mul, s1]; omega) (by rw [Int.sub_mul, s1]; omega)
    omega
  rw [c1, Int.one_mul] at s1
  obtain ⟨j, hj, hl⟩ := h3 k (by omega)
  have ej := E j; have ej' := E' j
  have bj := h1 j; have bj' := h1' j
  have s2 : (m j - m' j) * (2*(t:Int)+1) = p j - p 0 + p' 0 - p' j := by rw [Int.sub_mul]; omega
  have c2 : m j - m' j = 1 := by
    have a := small (k := m j - m' j - 1) (t := t) 0 (by omega) (by omega)
      (by rw [Int.sub_mul, s2]; omega) (by rw [Int.sub_mul, s2]; omega)
    omega
  rw [c2, Int.one_mul] at s2
  have := h5' j (by omega)
  omega

theorem ph_inj {d : Nat} {adj : Fin (d+1) → Fin (d+1) → Prop} {t : Nat} {m p m' p' : Fn (d+1)}
    (hm : L adj 1 m) (hp : AP adj m t p) (hm' : L adj 1 m') (hp' : AP adj m' t p')
    (e : ph t (m, p) = ph t (m', p')) : (m, p) = (m', p') := by
  have a := ph_le hm hp hm' hp' e
  have b := ph_le hm' hp' hm hp e.symm
  have E := ph_eq hm hp
  have E' := ph_eq hm' hp'
  rw [← e] at E'
  have h1 := ((AP_iff hm).1 hp).1
  have h1' := ((AP_iff hm').1 hp').1
  have key : ∀ i, m i = m' i ∧ p i = p' i := by
    intro i
    have ei := E i; have ei' := E' i
    have bi := h1 i; have bi' := h1' i
    have s : (m i - m' i) * (2*(t:Int)+1) = p i - p' i := by rw [Int.sub_mul]; omega
    have c := small (k := m i - m' i) (t := t) 0 (by omega) (by omega) (by rw [s]; omega) (by rw [s]; omega)
    have c : m i - m' i = 0 := by omega
    rw [c, Int.zero_mul] at s; exact ⟨by omega, by omega⟩
  have k1 : m = m' := funext fun i => (key i).1
  have k2 : p = p' := funext fun i => (key i).2
  rw [k1, k2]

theorem mod_of {a r q m : Int} (h : a = r + m * q) (h0 : 0 ≤ r) (h1 : r < m) : a % m = r := by
  rw [h, Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt h0 h1

theorem ph_surj {d : Nat} {adj : Fin (d+1) → Fin (d+1) → Prop} {t : Nat} {x : Fn (d+1)} (hx : L adj t x) :
    ∃ y : Fn (d+1) × Fn (d+1), (L adj 1 y.1 ∧ AP adj y.1 t y.2) ∧ ph t y = x := by
  obtain ⟨x0, hx⟩ := hx
  generalize hM : 2*(t:Int)+1 = M
  have hMp : 0 < M := by omega
  obtain ⟨ie, _, hmine⟩ := exists_min (fun i => (-(2 * x i) - M) % (2*M)) (fun _ => True) ⟨0, trivial⟩
  obtain ⟨qe, hqe⟩ : ∃ q, -(2 * x ie) - M = (-(2 * x ie) - M) % (2*M) + 2*M*q := ⟨_, (Int.emod_add_mul_ediv _ _).symm⟩
  have re0 := Int.emod_nonneg (-(2 * x ie) - M) (show 2*M ≠ 0 by omega)
  generalize he : (-(2 * x ie) - M) % (2*M) = e at *
  have e_le : e ≤ M := by
    have := hmine 0 trivial
    rw [x0, mod_of (r := M) (q := -1) (by omega) (by omega) (by omega)] at this; exact this
  have e_odd : e % 2 = 1 := by
    have : 2*M*qe = 2*(M*qe) := Int.mul_assoc _ _ _
    omega
  obtain ⟨ig, _, hminf⟩ := exists_min (fun i => (2 * x i + e) % (2*M)) (fun _ => True) ⟨0, trivial⟩
  obtain ⟨qf, hqf⟩ : ∃ q, 2 * x ig + e = (2 * x ig + e) % (2*M) + 2*M*q := ⟨_, (Int.emod_add_mul_ediv _ _).symm⟩
  have rf0 := Int.emod_nonneg (2 * x ig + e) (show 2*M ≠ 0 by omega)
  generalize hf : (2 * x ig + e) % (2*M) = f at *
  have f_le : f ≤ e := by
    have := hminf 0 trivial
    rw [x0, mod_of (r := e) (q := 0) (by omega) (by omega) (by omega)] at this; exact this
  have f_odd : f % 2 = 1 := by
    have : 2*M*qf = 2*(M*qf) := Int.mul_assoc _ _ _
    omega
  -- window starts at b = f - e
  let p : Fn (d+1) := fun i => (2 * x i + e - f) % M
  let m : Fn (d+1) := fun i => -((2 * x i + e - f) / M)
  have pm : ∀ i, 2 * x i + e - f = p i - m i * M := by
    intro i
    have := Int.emod_add_mul_ediv (2 * x i + e - f) M
    simp only [p, m]; rw [Int.neg_mul, Int.mul_comm _ M]; omega
  have pr : ∀ i, 0 ≤ p i ∧ p i < M := fun i => ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hMp⟩
  have uq : ∀ i u v, 2 * x i + e - f = u - v * M → 0 ≤ u → u < M → p i = u ∧ m i = v := by
    intro i u v h h0 h1
    have a := pm i; have b := pr i
    have s : (m i - v) * (2*(t:Int)+1) = p i - u := by rw [hM, Int.sub_mul]; omega
    have c := small (k := m i - v) (t := t) 0 (by omega) (by omega) (by rw [s]; omega) (by rw [s]; omega)
    have c : m i - v = 0 := by omega
    rw [c, Int.zero_mul] at s; exact ⟨by omega, by omega⟩
  have p00 : p 0 = e - f ∧ m 0 = 0 := uq 0 (e-f) 0 (by rw [x0]; omega) (by omega) (by omega)
  have par : ∀ i, p i % 2 = m i % 2 := by
    intro i; have := pm i
    have e1 : m i * M = 2*(m i * t) + m i := by rw [← hM, Int.mul_add, Int.mul_one, Int.mul_left_comm]
    omega
  have hm : L adj 1 m := by
    refine ⟨p00.2, ?_⟩
    intro i j hij
    have a := pm i; have b := pm j; have c := pr i; have c' := pr j
    have h := hx i j hij
    have s : (m i - m j) * (2*(t:Int)+1) = p i - p j - 2 * x i + 2 * x j := by rw [hM, Int.sub_mul]; omega
    have := small (k := m i - m j) (t := t) 1 (by omega) (by omega) (by rw [s, hM]; omega) (by rw [s, hM]; omega)
    omega
  have hp : AP adj m t p := by
    rw [AP_iff hm]
    refine ⟨fun i => ⟨(pr i).1, by have := (pr i).2; omega, par i⟩, ⟨ig, ?_⟩, ?_, ?_, ?_⟩
    · refine (uq ig 0 (-(2*qf)) ?_ (by omega) hMp).1
      have : -(2*qf) * M = -(2*M*qf) := by rw [Int.neg_mul, Int.mul_right_comm]
      omega
    · intro i hi
      have hj := uq ie (M - f) (2*qe+2) (by
        have : (2*qe+2) * M = 2*M*qe + 2*M := by rw [Int.add_mul, Int.mul_right_comm]
        omega) (by omega) (by omega)
      refine ⟨ie, by omega, ?_⟩
      apply Classical.byContradiction; intro hn
      have h1 := par i; have h2 := pr i; have h3 := pm i
      obtain ⟨w, hw⟩ : ∃ w, m i = 2*w+1 := ⟨m i / 2, by omega⟩
      have h4 := hminf i trivial
      rw [mod_of (r := p i - M + f) (q := -w) (by
        have : 2*M*(-w) = -(2*w*M) := by rw [Int.mul_neg, Int.mul_right_comm]
        rw [hw, Int.add_mul, Int.one_mul] at h3; omega) (by omega) (by omega)] at h4
      omega
    · intro i j hij hh
      have a := pm i; have b := pm j
      have h : (x i - x j).natAbs ≤ t := by
        rcases hij with h | h
        · exact hx i j h
        · have := hx j i h; omega
      rw [hh, Int.add_mul, Int.one_mul] at a; omega
    · intro i hi
      rw [p00.1]
      apply Classical.byContradiction; intro hn
      have h1 := par i; have h2 := pr i; have h3 := pm i
      obtain ⟨w, hw⟩ : ∃ w, m i = 2*w+1 := ⟨m i / 2, by omega⟩
      have h4 := hmine i trivial
      rw [mod_of (r := e - f - p i) (q := w) (by
        have : 2*M*w = 2*w*M := Int.mul_right_comm _ _ _
        rw [hw, Int.add_mul, Int.one_mul] at h3; omega) (by omega) (by omega)] at h4
      omega
  refine ⟨(m, p), ⟨hm, hp⟩, ?_⟩
  funext i
  have a := ph_eq hm hp i; have b := pm i
  rw [hM] at a; omega

theorem gp_L {d : Nat} (adj : Fin (d+1) → Fin (d+1) → Prop)
    (conn : ∀ S : Fin (d+1) → Prop, S 0 → (∀ i j, adj i j → (S i ↔ S j)) → ∀ i, S i) :
    Gp d (d+1) (L adj) := by
  obtain ⟨k, hk⟩ := cnt_L1 adj conn
  refine gp_map (fun t => ph t) ?_ ?_ ?_ (gp_sigma (L adj 1) k hk (fun m t p => AP adj m t p)
    (fun m _ => gp_Qf d _ _ _ (sz_all (d+1))))
  · rintro t ⟨m, p⟩ ⟨a, b⟩; exact ph_mem a b
  · rintro t ⟨m, p⟩ ⟨m', p'⟩ ⟨a, b⟩ ⟨a', b'⟩ e; exact ph_inj a b a' b' e
  · intro t x hx; exact ph_surj hx

theorem sum_upd (g : Nat → Nat) (j : Nat) : ∀ n, j < n →
    ((List.range n).map (fun i => (if i = j then 1 else 0) * g i)).sum = g j
  | 0, h => by omega
  | n+1, h => by
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases e : j = n
    · subst e
      have : ∀ m, m ≤ j → ((List.range m).map (fun i => (if i = j then 1 else 0) * g i)).sum = 0 := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm; rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
          have : m ≠ j := by omega
          simp [this]
      rw [this j (Nat.le_refl _)]; simp
    · rw [sum_upd g j n (by omega)]
      have : n ≠ j := fun h => e h.symm
      simp [this]

theorem G_gamma {d N : Nat} {f : Sq} (h : G d N f) :
    ∃ γ : Nat → Nat, ∀ t, f t = ((List.range (d/2+1)).map (fun j => γ j * Bs j (d-2*j) N t)).sum := by
  induction h with
  | zero =>
    refine ⟨fun _ => 0, fun t => ?_⟩
    induction (List.range (d/2+1)) with
    | nil => rfl
    | cons a l ih => simpa using ih
  | add _ _ a b =>
    obtain ⟨γ, hγ⟩ := a; obtain ⟨δ, hδ⟩ := b
    refine ⟨fun j => γ j + δ j, fun t => ?_⟩
    simp only [Ad, hγ, hδ]
    induction (List.range (d/2+1)) with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, List.sum_cons, Nat.add_mul] at *; omega
  | base j k h =>
    refine ⟨fun i => if i = j then 1 else 0, fun t => ?_⟩
    rw [sum_upd (fun i => Bs i (d-2*i) N t) j (d/2+1) (by omega)]
    have : d - 2*j = k := by omega
    rw [this]

theorem Zs_lam (f : Sq) : (fun t => if t = 0 then 0 else f (t-1)) = Zs f := by
  funext t; cases t with
  | zero => rfl
  | succ t => simp [Zs]

theorem Sm_lam (f : Sq) : (fun t => ((List.range (t+1)).map f).sum) = Sm f := by
  funext t
  induction t with
  | zero => simp [Sm, sumTo]
  | succ t ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    rw [ih]; simp [Sm, sumTo]

end SEP

/-- For a connected graph on `d+1` vertices, the numbers of integer points `x` with `x 0 = 0` and
`|x i - x j| ≤ t` on edges have generating function `(∑ γ_j z^j (1+z)^(d-2j)) / (1-z)^(d+1)` with all `γ_j ≥ 0`. -/
theorem main : ∀ (d : Nat) (adj : Fin (d+1) → Fin (d+1) → Prop),
    (∀ S : Fin (d+1) → Prop, S 0 → (∀ i j, adj i j → (S i ↔ S j)) → ∀ i, S i) →
    let mulZ : (Nat → Nat) → (Nat → Nat) := fun f t => if t = 0 then 0 else f (t-1)
    let mulOnePlusZ : (Nat → Nat) → (Nat → Nat) := fun f t => f t + mulZ f t
    let divOneMinusZ : (Nat → Nat) → (Nat → Nat) := fun f t => ((List.range (t+1)).map f).sum
    let one : Nat → Nat := fun t => if t = 0 then 1 else 0
    ∃ γ : Nat → Nat, ∀ t : Nat, ∃ l : List (Fin (d+1) → Int), l.Nodup ∧
      (∀ x, x ∈ l ↔ x 0 = 0 ∧ ∀ i j, adj i j → (x i - x j).natAbs ≤ t) ∧
      l.length = ((List.range (d/2+1)).map (fun j => γ j *
        Nat.repeat mulZ j (Nat.repeat mulOnePlusZ (d-2*j) (Nat.repeat divOneMinusZ (d+1) one)) t)).sum := by
  intro d adj conn mulZ mulOnePlusZ divOneMinusZ one
  have e1 : mulZ = SEP.Zs := funext SEP.Zs_lam
  have e2 : mulOnePlusZ = SEP.Pl := by
    funext f t; show f t + mulZ f t = _; rw [e1]; rfl
  have e3 : divOneMinusZ = SEP.Sm := funext SEP.Sm_lam
  have e4 : one = SEP.dl := by funext t; cases t <;> rfl
  rw [e1, e2, e3, e4]
  obtain ⟨f, hf, hc⟩ := SEP.gp_L adj conn
  obtain ⟨γ, hγ⟩ := SEP.G_gamma hf
  refine ⟨γ, fun t => ?_⟩
  obtain ⟨l, a, b, c⟩ := hc t
  exact ⟨l, a, b, c.trans (hγ t)⟩
