import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27619.Chk

noncomputable section

def neg (l : Nat) : Nat :=
  match Nat.beq (Nat.mod l (nat_lit 2)) (nat_lit 0) with
  | true => Nat.add l (nat_lit 1)
  | false => Nat.sub l (nat_lit 1)

def bit (T l : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight T l) (nat_lit 1)) (nat_lit 1)

def setBit (T u : Nat) : Nat := Nat.lor T (Nat.shiftLeft (nat_lit 1) u)

theorem bit_eq_testBit (T l : Nat) : bit T l = T.testBit l := by
  have h : Nat.land (Nat.shiftRight T l) 1 = (T >>> l) % 2 := Nat.and_one_is_mod _
  unfold bit
  rw [h, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Bool.eq_iff_iff,
    decide_eq_true_eq]
  exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩

theorem bit_setBit (T u l : Nat) : bit (setBit T u) l = (bit T l || decide (u = l)) := by
  have h : setBit T u = T ||| (1 <<< u) := rfl
  rw [h, bit_eq_testBit, bit_eq_testBit, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

def litVal (a : Nat → Bool) (l : Nat) : Bool := a (l / 2) == (l % 2 == 0)

def ClauseSat (a : Nat → Bool) (c : List Nat) : Prop := ∃ l ∈ c, litVal a l = true

def FormulaSat (F : List (List Nat)) : Prop := ∃ a : Nat → Bool, ∀ c ∈ F, ClauseSat a c

theorem litVal_neg (a : Nat → Bool) (l : Nat) : litVal a (neg l) = !litVal a l := by
  have hn : neg l = if l % 2 = 0 then l + 1 else l - 1 := by
    unfold neg
    cases hb : Nat.beq (Nat.mod l 2) 0 with
    | false =>
      have h1 : ¬ (l % 2 = 0) := Nat.ne_of_beq_eq_false hb
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]; rfl
    | true =>
      have h1 : l % 2 = 0 := Nat.eq_of_beq_eq_true hb
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
  rw [hn]
  unfold litVal
  by_cases h : l % 2 = 0
  · have h1 : (l + 1) / 2 = l / 2 := by omega
    have h2 : (l + 1) % 2 = 1 := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), h1, h2, h]
    cases a (l / 2) <;> rfl
  · have h1 : (l - 1) / 2 = l / 2 := by omega
    have h2 : (l - 1) % 2 = 0 := by omega
    have h3 : l % 2 = 1 := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), h1, h2, h3]
    cases a (l / 2) <;> rfl

inductive Trie where
  | nil : Trie
  | node (v : Option Nat) (l r : Trie) : Trie

namespace Trie

def get (t : Trie) : Nat → Option Nat :=
  Trie.rec (motive := fun _ => Nat → Option Nat) (fun _ => none)
    (fun v _ _ ihl ihr k =>
      Bool.rec
        (Bool.rec (ihr (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1))) (ihl (Nat.div k (nat_lit 2)))
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        v (Nat.beq k (nat_lit 0))) t

def root (t : Trie) : Option Nat := Trie.rec (motive := fun _ => Option Nat) none (fun v _ _ _ _ => v) t
def left (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ l _ _ _ => l) t
def right (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ _ r _ _ => r) t

def set (fuel : Nat) : Trie → Nat → Option Nat → Trie :=
  Nat.rec (motive := fun _ => Trie → Nat → Option Nat → Trie) (fun t _ _ => t)
    (fun _ ih t k o =>
      Bool.rec
        (Bool.rec (.node t.root t.left (ih t.right (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1)) o))
          (.node t.root (ih t.left (Nat.div k (nat_lit 2)) o) t.right)
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        (.node o t.left t.right) (Nat.beq k (nat_lit 0))) fuel

def All (P : Nat → Prop) : Trie → Prop
  | .nil => True
  | .node v l r => (∀ c, v = some c → P c) ∧ All P l ∧ All P r

theorem All.get {P : Nat → Prop} :
    ∀ {t : Trie} {k : Nat} {c : Nat}, All P t → t.get k = some c → P c
  | .nil, _, _, _, h => by simp [Trie.get] at h
  | .node v l r, k, c, ⟨hv, hl, hr⟩, h => by
    change Bool.rec (Bool.rec (r.get _) (l.get _) _) v _ = some c at h
    cases h0 : Nat.beq k 0
    · rw [h0] at h
      cases h1 : Nat.beq (Nat.mod k 2) 1
      · rw [h1] at h; exact All.get hr h
      · rw [h1] at h; exact All.get hl h
    · rw [h0] at h; exact hv c h

theorem All.root {P : Nat → Prop} {t : Trie} (h : All P t) :
    ∀ c, t.root = some c → P c := by
  cases t with
  | nil => intro c hc; cases hc
  | node v l r => exact h.1

theorem All.left {P : Nat → Prop} {t : Trie} (h : All P t) : All P t.left := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.1

theorem All.right {P : Nat → Prop} {t : Trie} (h : All P t) : All P t.right := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.2

theorem All.set {P : Nat → Prop} :
    ∀ (fuel : Nat) {t : Trie} (k : Nat) {o : Option Nat},
      All P t → (∀ c, o = some c → P c) → All P (Trie.set fuel t k o)
  | 0, _, _, _, ht, _ => ht
  | fuel + 1, t, k, o, ht, ho => by
    change All P (Bool.rec (Bool.rec (.node t.root t.left (Trie.set fuel t.right _ o))
      (.node t.root (Trie.set fuel t.left _ o) t.right) _) (.node o t.left t.right) _)
    cases h0 : Nat.beq k 0
    · cases h1 : Nat.beq (Nat.mod k 2) 1
      · exact ⟨ht.root, ht.left, All.set fuel _ ht.right ho⟩
      · exact ⟨ht.root, All.set fuel _ ht.left ho, ht.right⟩
    · exact ⟨ho, ht.left, ht.right⟩

end Trie

theorem bit_land (x y l : Nat) : bit (Nat.land x y) l = (bit x l && bit y l) := by
  rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit]
  exact Nat.testBit_and x y l

theorem bit_xor (x y l : Nat) : bit (Nat.xor x y) l = (bit x l ^^ bit y l) := by
  rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit]
  exact Nat.testBit_xor x y l

theorem bit_zero (l : Nat) : bit 0 l = false := by
  rw [bit_eq_testBit]; exact Nat.zero_testBit l

theorem bit_pow (u l : Nat) : bit (Nat.shiftLeft 1 u) l = decide (u = l) := by
  have h : Nat.shiftLeft 1 u = 1 <<< u := rfl
  rw [bit_eq_testBit, h, Nat.one_shiftLeft, Nat.testBit_two_pow]

def mask : List Nat → Nat
  | [] => 0
  | l :: ls => setBit (mask ls) l

theorem bit_mask : ∀ (c : List Nat) (l : Nat), bit (mask c) l = true ↔ l ∈ c
  | [], l => by simp [mask, bit_zero]
  | x :: xs, l => by
    rw [mask, bit_setBit, Bool.or_eq_true, bit_mask xs l, decide_eq_true_eq, List.mem_cons]
    exact ⟨fun h => h.elim Or.inr (fun h => Or.inl h.symm),
      fun h => h.elim (fun h => Or.inr h.symm) Or.inl⟩

abbrev Cont := Trie → Nat → Bool → Nat → Nat → Nat → Bool

def stepRead (k : Cont) (db : Trie) (id C F P x : Nat) : Bool :=
  Bool.rec
    (Bool.rec (k db id false (setBit C x) F P) (k db id true C C 0) (Nat.beq x (nat_lit 0)))
    (k db (Nat.succ x) false C F P)
    (Nat.beq id (nat_lit 0))

def stepUnit (k : Cont) (db : Trie) (id C F P x : Nat) : Bool :=
  Bool.rec false (k db id true C (setBit F (neg x)) 0) (Nat.beq P (Nat.shiftLeft (nat_lit 1) x))

def stepClause (k : Cont) (db : Trie) (id C F D : Nat) : Bool :=
  Bool.rec (k db id true C F (Nat.xor D (Nat.land D F)))
    (Bool.rec (k (db.set 64 (Nat.sub id (nat_lit 1)) (some C)) 0 false 0 0 0) true
      (Nat.beq C (nat_lit 0)))
    (Nat.beq (Nat.xor D (Nat.land D F)) (nat_lit 0))

def stepHint (k : Cont) (db : Trie) (id C F x : Nat) : Bool :=
  Option.rec false (stepClause k db id C F) (db.get x)

def tokenStep (k : Cont) (x : Nat) : Cont := fun db id mode C F P =>
  Bool.rec (stepRead k db id C F P x)
    (Bool.rec (stepUnit k db id C F P x) (stepHint k db id C F x) (Nat.beq P (nat_lit 0)))
    mode

def stop : Cont := fun _ _ _ _ _ _ => false

def runS (e : Cont) (toks : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e (fun x _ k => tokenStep k x) toks

def runWord (W M fuel w : Nat) (k : Cont) : Cont :=
  Nat.rec (motive := fun _ => Nat → Cont) (fun _ => k)
    (fun _ ih w =>
      Bool.rec (tokenStep (ih (Nat.shiftRight w W)) (Nat.land w M)) k (Nat.beq w (nat_lit 1)))
    fuel w

def fuelW : Nat := 1024

def runW (e : Cont) (W : Nat) (words : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e
    (fun w _ k => runWord W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) fuelW w k) words

def entryIn (db : Trie) (e : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun q lits _ =>
      Option.rec false (fun D => Nat.beq D (mask lits)) (db.get (Nat.sub q (nat_lit 1)))) e

def verify (B : List (List Nat)) : Cont := fun db _ _ _ _ _ =>
  List.rec (motive := fun _ => Bool) true (fun e _ ih => Bool.rec false ih (entryIn db e)) B

def loadF : List (List Nat) → List Nat → Trie → Trie
  | [], _, t => t
  | _ :: _, [], t => t
  | c :: cs, q :: qs, t =>
    loadF cs qs (Bool.rec (t.set 64 (Nat.sub q 1) (some (mask c))) t (Nat.beq q 0))

def loadB : List (List Nat) → Trie → Trie
  | [], t => t
  | [] :: es, t => loadB es t
  | (q :: lits) :: es, t => loadB es (t.set 64 (Nat.sub q 1) (some (mask lits)))

def check (F : List (List Nat)) (fk : List Nat) (toks : List Nat) : Bool :=
  runS stop toks (loadF F fk .nil) 0 false 0 0 0

def checkW (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadF F fk .nil) 0 false 0 0 0

def checkFirst (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) : Bool :=
  runW (verify B) W words (loadF F fk .nil) 0 false 0 0 0

def checkSeg (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat)) : Bool :=
  runW (verify B') W words (loadB B .nil) 0 false 0 0 0

def checkLast (B : List (List Nat)) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadB B .nil) 0 false 0 0 0

section Soundness

variable (a : Nat → Bool)

def MaskSat (m : Nat) : Prop := ∃ l, bit m l = true ∧ litVal a l = true

def BitsFalse (F : Nat) : Prop := ∀ l, bit F l = true → litVal a l = false

def EntriesSat (B : List (List Nat)) : Prop := ∀ e ∈ B, ClauseSat a e.tail

def HintInv (C F P : Nat) : Prop :=
  (∀ x, bit C x = true → litVal a x = false) →
    BitsFalse a F ∧ (P = 0 ∨ ∃ w, bit P w = true ∧ litVal a w = true)

theorem witness_U {F D : Nat} (hF : BitsFalse a F) (hD : MaskSat a D) :
    ∃ w, bit (Nat.xor D (Nat.land D F)) w = true ∧ litVal a w = true := by
  obtain ⟨w, hwD, hwv⟩ := hD
  have hwF : bit F w = false := by
    cases hb : bit F w
    · rfl
    · rw [hF w hb] at hwv; exact absurd hwv (by simp)
  exact ⟨w, by rw [bit_xor, bit_land, hwD, hwF]; rfl, hwv⟩

def Good (Q : Prop) (k : Cont) : Prop :=
  ∀ db id mode C F P, db.All (MaskSat a) → (mode = true → HintInv a C F P) →
    k db id mode C F P = true → Q

theorem stop_good (Q : Prop) : Good a Q stop := by
  intro _ _ _ _ _ _ _ _ h
  exact absurd h (by simp [stop])

theorem tokenStep_good {Q : Prop} {k : Cont} (hk : Good a Q k) (x : Nat) :
    Good a Q (tokenStep k x) := by
  intro db id mode C F P hdb hinv h
  change Bool.rec (stepRead k db id C F P x)
    (Bool.rec (stepUnit k db id C F P x) (stepHint k db id C F x) (Nat.beq P 0)) mode = true at h
  cases mode with
  | false =>
    change Bool.rec
      (Bool.rec (k db id false (setBit C x) F P) (k db id true C C 0) (Nat.beq x 0))
      (k db (Nat.succ x) false C F P) (Nat.beq id 0) = true at h
    cases hi : Nat.beq id 0
    · rw [hi] at h
      cases hx : Nat.beq x 0
      · rw [hx] at h
        exact hk db id false _ F P hdb (by simp) h
      · rw [hx] at h
        exact hk db id true C C 0 hdb (fun _ hC => ⟨hC, Or.inl rfl⟩) h
    · rw [hi] at h
      exact hk db _ false C F P hdb (by simp) h
  | true =>
    have hinv := hinv rfl
    cases hP : Nat.beq P 0
    ·
      rw [hP] at h
      change Bool.rec false (k db id true C (setBit F (neg x)) 0)
        (Nat.beq P (Nat.shiftLeft 1 x)) = true at h
      cases hu : Nat.beq P (Nat.shiftLeft 1 x)
      · rw [hu] at h; exact absurd h (by simp)
      · rw [hu] at h
        refine hk db id true C _ 0 hdb (fun _ hC => ⟨?_, Or.inl rfl⟩) h
        obtain ⟨hF, hPw⟩ := hinv hC
        rcases hPw with hP0 | ⟨w, hw, hwv⟩
        · rw [hP0] at hP; exact absurd hP (by simp)
        · rw [Nat.eq_of_beq_eq_true hu, bit_pow, decide_eq_true_eq] at hw
          subst hw
          intro l hl
          rw [bit_setBit, Bool.or_eq_true, decide_eq_true_eq] at hl
          rcases hl with hl | rfl
          · exact hF l hl
          · rw [litVal_neg, hwv]; rfl
    ·
      rw [hP] at h
      change Option.rec false (stepClause k db id C F) (db.get x) = true at h
      cases hg : db.get x with
      | none => rw [hg] at h; exact absurd h (by simp)
      | some D =>
        rw [hg] at h
        have hD : MaskSat a D := Trie.All.get hdb hg
        change Bool.rec (k db id true C F (Nat.xor D (Nat.land D F)))
          (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0 0) true
            (Nat.beq C 0))
          (Nat.beq (Nat.xor D (Nat.land D F)) 0) = true at h
        cases hU : Nat.beq (Nat.xor D (Nat.land D F)) 0
        · rw [hU] at h
          refine hk db id true C F _ hdb (fun _ hC => ⟨(hinv hC).1, Or.inr ?_⟩) h
          exact witness_U a (hinv hC).1 hD
        · rw [hU] at h

          have hCsat : MaskSat a C := by
            apply Classical.byContradiction
            intro hn
            have hC : ∀ y, bit C y = true → litVal a y = false := by
              intro y hy
              cases hv : litVal a y
              · rfl
              · exact absurd ⟨y, hy, hv⟩ hn
            obtain ⟨w, hw, _⟩ := witness_U a (hinv hC).1 hD
            rw [Nat.eq_of_beq_eq_true hU, bit_zero] at hw
            exact absurd hw (by simp)
          cases hC0 : Nat.beq C 0
          · rw [hC0] at h
            exact hk _ _ false 0 0 0
              (Trie.All.set 64 _ hdb (fun c hc => by cases hc; exact hCsat)) (by simp) h
          · obtain ⟨w, hw, _⟩ := hCsat
            rw [Nat.eq_of_beq_eq_true hC0, bit_zero] at hw
            exact absurd hw (by simp)

theorem runS_good {Q : Prop} {e : Cont} (he : Good a Q e) :
    ∀ toks : List Nat, Good a Q (runS e toks)
  | [] => he
  | x :: xs => tokenStep_good a (runS_good he xs) x

theorem runWord_good {Q : Prop} (W M : Nat) {k : Cont} (hk : Good a Q k) :
    ∀ fuel w, Good a Q (runWord W M fuel w k)
  | 0, _ => hk
  | fuel + 1, w => by
    change Good a Q (Bool.rec (tokenStep (runWord W M fuel (Nat.shiftRight w W) k)
      (Nat.land w M)) k (Nat.beq w 1))
    cases Nat.beq w 1
    · exact tokenStep_good a (runWord_good W M hk fuel _) _
    · exact hk

theorem runW_good {Q : Prop} {e : Cont} (he : Good a Q e) (W : Nat) :
    ∀ words : List Nat, Good a Q (runW e W words)
  | [] => he
  | w :: ws => by
    have h := runWord_good a W (Nat.sub (Nat.shiftLeft 1 W) 1) (runW_good he W ws) fuelW w
    exact h

theorem clauseSat_of_maskSat {c : List Nat} (h : MaskSat a (mask c)) : ClauseSat a c := by
  obtain ⟨l, hl, hv⟩ := h
  exact ⟨l, (bit_mask c l).mp hl, hv⟩

theorem maskSat_of_clauseSat {c : List Nat} (h : ClauseSat a c) : MaskSat a (mask c) := by
  obtain ⟨l, hl, hv⟩ := h
  exact ⟨l, (bit_mask c l).mpr hl, hv⟩

theorem verify_good (B : List (List Nat)) : Good a (EntriesSat a B) (verify B) := by
  intro db _ _ _ _ _ hdb _ h
  induction B with
  | nil => intro e he; simp at he
  | cons e es ih =>
    change Bool.rec false (List.rec (motive := fun _ => Bool) true
      (fun e _ ih => Bool.rec false ih (entryIn db e)) es) (entryIn db e) = true at h
    cases he : entryIn db e
    · rw [he] at h; exact absurd h (by simp)
    · rw [he] at h
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · cases e' with
        | nil => simp [entryIn] at he
        | cons q lits =>
          change Option.rec false (fun D => Nat.beq D (mask lits)) (db.get (Nat.sub q 1)) = true
            at he
          cases hg : db.get (Nat.sub q 1) with
          | none => rw [hg] at he; exact absurd he (by simp)
          | some D =>
            rw [hg] at he
            have hD := Trie.All.get hdb hg
            rw [Nat.eq_of_beq_eq_true he] at hD
            exact clauseSat_of_maskSat a hD
      · exact ih h e' he'

theorem loadF_all : ∀ (F : List (List Nat)) (fk : List Nat) {t : Trie}, t.All (MaskSat a) →
    (∀ c ∈ F, ClauseSat a c) → (loadF F fk t).All (MaskSat a)
  | [], _, _, ht, _ => ht
  | _ :: _, [], _, ht, _ => ht
  | c :: cs, q :: qs, t, ht, hF => by
    unfold loadF
    apply loadF_all cs qs _ (fun c' hc' => hF c' (List.mem_cons_of_mem _ hc'))
    cases Nat.beq q 0
    · exact Trie.All.set 64 _ ht (fun c' hc' => by
        cases hc'; exact maskSat_of_clauseSat a (hF c List.mem_cons_self))
    · exact ht

theorem loadB_all : ∀ (B : List (List Nat)) {t : Trie}, t.All (MaskSat a) →
    EntriesSat a B → (loadB B t).All (MaskSat a)
  | [], _, ht, _ => ht
  | [] :: es, _, ht, hB => loadB_all es ht (fun e he => hB e (List.mem_cons_of_mem _ he))
  | (q :: lits) :: es, t, ht, hB => by
    unfold loadB
    apply loadB_all es _ (fun e he => hB e (List.mem_cons_of_mem _ he))
    exact Trie.All.set 64 _ ht (fun c' hc' => by
      cases hc'; exact maskSat_of_clauseSat a (hB _ List.mem_cons_self))

end Soundness

theorem check_sound (F : List (List Nat)) (fk toks : List Nat) (h : check F fk toks = true) :
    ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runS_good a (stop_good a False) toks _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem checkW_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (h : checkW F fk W words = true) : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runW_good a (stop_good a False) W words _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem checkFirst_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) (h : checkFirst F fk W words B = true) :
    ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a B := fun a ha =>
  runW_good a (verify_good a B) W words _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem checkSeg_sound (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat))
    (h : checkSeg B W words B' = true) : ∀ a, EntriesSat a B → EntriesSat a B' := fun a hB =>
  runW_good a (verify_good a B') W words _ _ false 0 0 0
    (loadB_all a B (t := .nil) trivial hB) (by simp) h

theorem checkLast_sound (B : List (List Nat)) (W : Nat) (words : List Nat)
    (h : checkLast B W words = true) : ∀ a, EntriesSat a B → False := fun a hB =>
  runW_good a (stop_good a False) W words _ _ false 0 0 0
    (loadB_all a B (t := .nil) trivial hB) (by simp) h

def unpackWord (W M fuel w : Nat) (rest : List Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => rest)
    (fun _ ih w => Bool.rec (Nat.land w M :: ih (Nat.shiftRight w W)) rest (Nat.beq w (nat_lit 1)))
    fuel w

def unpack (W : Nat) (words : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) []
    (fun w _ ih => unpackWord W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) 1024 w ih)
    words

def decodeF (toks : List Nat) : List (List Nat) :=
  List.rec (motive := fun _ => List (List Nat)) []
    (fun x _ acc =>
      Bool.rec (List.rec (motive := fun _ => List (List Nat)) [[x]] (fun c cs _ => (x :: c) :: cs) acc)
        ([] :: acc) (Nat.beq x (nat_lit 0)))
    toks

end

end PEqualNP.Outside.L_lib_27619.Chk

namespace PEqualNP.Outside.L_lib_27619
open PEqualNP.Outside.L_lib_27619.Chk

def cnfC (k n : ℕ) (E : List (ℕ × ℕ)) : List (List ℕ) :=
  (List.range n).map (fun v => (List.range k).map (fun c => 2 * (k * v + c + 1))) ++
  E.flatMap (fun e => (List.range k).map (fun c => [2 * (k * e.1 + c + 1) + 1, 2 * (k * e.2 + c + 1) + 1]))

open Classical in
theorem col_sat (k n : ℕ) (hk : 0 < k) (E : List (ℕ × ℕ)) (col : ℕ → Fin k)
    (h : ∀ e ∈ E, col e.1 ≠ col e.2) : FormulaSat (cnfC k n E) := by
  let a : ℕ → Bool := fun x => decide (1 ≤ x ∧ ((col ((x - 1) / k)) : ℕ) = (x - 1) % k)
  have av : ∀ v c, c < k → (a (k * v + c + 1) = true ↔ ((col v) : ℕ) = c) := by
    intro v c hc
    have h1 : (k * v + c + 1 - 1) / k = v := by
      rw [show k * v + c + 1 - 1 = c + k * v by omega, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hc]; simp
    have h2 : (k * v + c + 1 - 1) % k = c := by
      rw [show k * v + c + 1 - 1 = c + k * v by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    simp only [a, h1, h2, decide_eq_true_eq]; omega
  have lp : ∀ x, litVal a (2 * x) = a x := by
    intro x; unfold litVal; rw [show 2 * x / 2 = x by omega, show 2 * x % 2 = 0 by omega]; simp
  have ln : ∀ x, litVal a (2 * x + 1) = !a x := by
    intro x; unfold litVal; rw [show (2 * x + 1) / 2 = x by omega, show (2 * x + 1) % 2 = 1 by omega]
    cases a x <;> rfl
  refine ⟨a, ?_⟩
  intro cl hcl
  simp only [cnfC, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hcl
  rcases hcl with ⟨v, _, rfl⟩ | ⟨e, he, c, hc, rfl⟩
  · refine ⟨2 * (k * v + (col v : ℕ) + 1), List.mem_map.2 ⟨_, List.mem_range.2 (col v).isLt, rfl⟩, ?_⟩
    rw [lp, av _ _ (col v).isLt]
  · by_cases h1 : ((col e.1) : ℕ) = c
    · have h2 : ((col e.2) : ℕ) ≠ c := fun h2 => h e he (Fin.ext (h1.trans h2.symm))
      have hf : a (k * e.2 + c + 1) = false := by
        cases hh : a (k * e.2 + c + 1)
        · rfl
        · exact absurd ((av _ _ hc).1 hh) h2
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
      rw [ln, hf]; rfl
    · have hf : a (k * e.1 + c + 1) = false := by
        cases hh : a (k * e.1 + c + 1)
        · rfl
        · exact absurd ((av _ _ hc).1 hh) h1
      refine ⟨_, List.mem_cons_self .., ?_⟩
      rw [ln, hf]; rfl

def E0 : List (ℕ × ℕ) := [(0, 3), (0, 34), (0, 35), (1, 8), (1, 29), (1, 48), (2, 7), (2, 25), (2, 32), (2, 49), (3, 17), (3, 18), (3, 33), (4, 28), (4, 34), (4, 35), (5, 22), (5, 26), (5, 39), (6, 25), (6, 29), (6, 49), (7, 16), (7, 29), (8, 9), (8, 24), (8, 47), (9, 29), (9, 42), (10, 23), (10, 39), (10, 41), (11, 22), (11, 23), (11, 34), (11, 45), (12, 22), (12, 23), (12, 39), (13, 15), (13, 19), (13, 25), (13, 32), (14, 15), (14, 19), (14, 43), (14, 46), (15, 27), (15, 40), (16, 31), (16, 48), (16, 49), (17, 21), (17, 37), (17, 44), (18, 21), (18, 35), (18, 50), (19, 29), (20, 29), (20, 43), (20, 47), (21, 28), (21, 38), (22, 41), (23, 26), (24, 31), (24, 38), (24, 48), (25, 27), (26, 33), (26, 41), (27, 29), (28, 36), (28, 37), (29, 30), (29, 31), (29, 32), (29, 40), (29, 46), (29, 51), (30, 48), (30, 49), (33, 44), (34, 36), (34, 39), (34, 51), (35, 37), (36, 38), (37, 50), (38, 50), (39, 45), (40, 43), (41, 45), (42, 43), (42, 46), (42, 47), (44, 50), (44, 51), (47, 51)]

def fk : List ℕ := [1,  2,  3,  4,  5,  6,  7,  8,  9,  10,  11,  12,  13,  14,  15,  16,  17,  18,  19,  20,  21,  22,  23,  24,  25,  26,  27,  28,  29,  30,  31,  32,  33,  34,  35,  36,  37,  38,  39,  40,  41,  42,  43,  44,  45,  46,  47,  48,  49,  50,  51,  52,  53,  54,  55,  56,  57,  58,  59,  60,  61,  62,  63,  64,  65,  66,  67,  68,  69,  70,  71,  72,  73,  74,  75,  76,  77,  78,  79,  80,  81,  82,  83,  84,  85,  86,  87,  88,  89,  90,  91,  92,  93,  94,  95,  96,  97,  98,  99,  100,  101,  102,  103,  104,  105,  106,  107,  108,  109,  110,  111,  112,  113,  114,  115,  116,  117,  118,  119,  120,  121,  122,  123,  124,  125,  126,  127,  128,  129,  130,  131,  132,  133,  134,  135,  136,  137,  138,  139,  140,  141,  142,  143,  144,  145,  146,  147,  148,  149,  150,  151,  152,  153,  154,  155,  156,  157,  158,  159,  160,  161,  162,  163,  164,  165,  166,  167,  168,  169,  170,  171,  172,  173,  174,  175,  176,  177,  178,  179,  180,  181,  182,  183,  184,  185,  186,  187,  188,  189,  190,  191,  192,  193,  194,  195,  196,  197,  198,  199,  200,  201,  202,  203,  204,  205,  206,  207,  208,  209,  210,  211,  212,  213,  214,  215,  216,  217,  218,  219,  220,  221,  222,  223,  224,  225,  226,  227,  228,  229,  230,  231,  232,  233,  234,  235,  236,  237,  238,  239,  240,  241,  242,  243,  244,  245,  246,  247,  248,  249,  250,  251,  252,  253,  254,  255,  256,  257,  258,  259,  260,  261,  262,  263,  264,  265,  266,  267,  268,  269,  270,  271,  272,  273,  274,  275,  276,  277,  278,  279,  280,  281,  282,  283,  284,  285,  286,  287,  288,  289,  290,  291,  292,  293,  294,  295,  296,  297,  298,  299,  300,  301,  302,  303,  304,  305,  306,  307,  308,  309,  310,  311,  312,  313,  314,  315,  316,  317,  318,  319,  320,  321,  322,  323,  324,  325,  326,  327,  328,  329,  330,  331,  332,  333,  334,  335,  336,  337,  338,  339,  340,  341,  342,  343,  344,  345,  346,  347,  348,  349,  350,  351,  352]

def words : List ℕ := [
  0x134068056d0aa05dc85692a8386c08ab6266b6a001c6ae411a2c81136b48d653420542c0340b642a550c8d8dc1203000e2dd028ec00d7411c8d002b0580ab634d92820020793c2648940c4600795b385e77169e5871b004b16265301623645930c0180191c00163e49590680819a086e7e8e0bc78098fd547689800aa07538d0b9ff678cafe0ebc2c580c36d2ad8e4b284d9b9701e14019772c159d42651049004e701ca14f6e55bc55871b8bc84012d902c50a45930c0180191c00163e49590680819a086e7e8e0bc78098fd547689800aa07538d0ba33617fd9e0f497a0a1eec62dadc12401ca14f6e579c7a2f210049240b130db4287d761fdd51e17c20571daa4169c0090419fe7ab3d9937040992d4c1b4e5ad52c3305a0a76c2db02342e8cd4a0f4f800aa068a1e024767d1a0206e3f060041644920c24f6a32d9c12401ca154b0c5bc562f2191c012564004b1fcb1194301c59b495ed075713ce3c00832c4c05a295a09cc61004accc559a6d60c38d80258b13214ed8b329035882028abd8e4e4c06425664dc114c1b54b0caaab52c31871b004b1629c32186d63195cae52cd5c078c4105dca4cecc004b24eb6325aa92f41441ac2f76316d6e60b01657f181746ea70215405123a048f4fc55b18d8109b250d47c1001028020f278348a13244a06326180c00f2b67495962f3b824802d3c8e50ac38dbce3d1790c8e0092b200258fe589946567a9c08551a1740513195f8e81258b00f4fc55b18d8109b250d5001001250300f27a5df92818b003f2b672fd9064b504ed661b3cb6c83942af630c38dc5e42007f2c52432b2300b40e8d0b8af688cd4a0f4f800aa068a1e024767d2cda4680829ac06f6a4d59872853ab89e71e8bc865b6430d9c276b003f96292320cad4c02d03a342e2bda2335283d3e002a81a2878091d9f468081bda8b36929accca77620805c07639386248169e472853ab89871b79c7a2f2196d90c367003f962921904ed61e5ccad7729950c64c3094b3646ca31040cec96007d7efb929112818050052e81068fc12405bc557b18004b16292320ded40d2aab8a2a93c04cb80f3bae4beb6001d0c059295a450f7a53d58b08159781f055d9756a00833c8c057b4034a6b328abd88204c0658e4e4e92c256632b217c1f60bf12c184aa0068081b9f878091da26002a81d4e342e8cd860f494dc11e8285306deec654b0cb6b72aaac728552c317b1861c6de71e8bc865b64003f96292308cace194e9bd3249150181c02149d02250950c65365139c05a79004b1629a3204acc07189e05e4733040200231b341e4f004a4c82c0959692f41441ac2f76316d6e60b0156c6595fc605d1ba9c085501448e8123d3f0d81035b126cdc28030acea132889ce03942b0e36f38f45e420096bf962921959004112683c92c41026032c75a275620061268aa12b1840cac831b297c1f910c182fc939152c18060052a80058f812405ec60cecf92ca1701e5dcb16f15004b562921ad885709a84157702151581d01a91657e008cc19fc5ab0838b6ba2bad4f0132e03ceead2faa8a40d28d80eae252c3000b14d180b054b006d530553b0938192f03d32af2eaa400a44d180a360,
  0x1163884b0b6b385a615291a2daaf88b7848db9806cbc031bb3844d14d91816454eb260d1016a783513a6286150fae4553ed39c3767a7370b9682494ca8df2900ba36f0837923ee6009cccdf6e9bd028829221a41f4297809df34b76cce202d67089dea789a79a29b260308c0b7ebd89ea224a59157825a8c8a971fa2e2a9f69ce0013999a391a82bc05912a143990980c100149ea8129b1e02777a3c800a21a4df9797dc28466850069476e76de22a9f69ce07e8b25a8d3ef7004e6668e46a29057816c4e8d11a5bb84ef814bc6f2008a3f1f4ec46a2af2297cd2df6f5880b5116e89d189aa7119addc2778de5fb0b00451d8a347235156e7a2182cf814a2542fb4913018400513d5043480fd164b51801f8f146a2af21643bd112657c0a444057ec2c4a69510694307655dc30030a8d0043c0bdd9ab3934b4dc02571dd5f74c028e2242d6808a234567ccc426a87d722a9f69ce0e6e172d04013999bb53c8a415e046d91e35ec00600001a882391a008021e0b2172d86b5d9021350459a5a36950010e651a033770aa05b285691b8246c089c4ac6b2980104723405eec030b958325438048d81137b64d2d0400550af057071565b0d0103e636c08daa3a0a8d005756bce95b1335b503a5f0038da282395d4ba1e022bac81b309a4a4d41185006d91e0646c17ba01800051c074bed79d001c6d1411c8057502894d22332a8834880b27e12877a3e052fba63f52712169081511a28fd1c21353b04eefbabc5504e0612ee68ba3a85f04d5210519154fb4e70009cccdd28fb985912f543991f42910015fb0b129a5441a4fc1990216696830030bdd1972e6bcea182c7109616d670b4c2a52345b55f116f091f34b6dcc0365e018de202d6708a274668cd0466b87d722a9f41bc9bb3d39b85cb4150be1174769ce0013999bbdd28fba88daadc6c8f0dc1203000e256028d400d63905c057411b55b8d91e1b82406001c4ac051a85806192d33042cb9735e750c163884ac98342dace169854a49e0d1a2daa385abe22fc14b7848f9a5b6e601b2f00c6f1016b384513a334668ee13bc6e0fb7aa202ced5321d410fae4553e83793767a7370b9682a17c22e8ed39c002733374a3c977385bf052a20d3e5229f338f814200290d20253610518a17c08ccafb7a801e28f44dc0143f4890d20f814bc04efba63be691216b4044ed534453acf4d128184405bf5ec4f511252d154f90518474c13548006923d174751138188a0b135488932a382e2202a45f22534a88349f84be052fbb9286e28d4ba1d28440591d36d01133e664b530fd1c21353b04eefb83f69af1a39253e008ab493ea4260311c1727a89228d45058840a44bd48292003ed1886250fae4a126031101627a9516664805c480547be0466800285188625082e2a325031181727a89228d45058840a43bd07e917c0a5f70a500693f6f51db91e9844a548c0b22a699c2268cd09aa720a3c466b24a7dfb4d00455ded2b8280940c430589ea5459992017120151af71099c009f472209822b7a889c0c4505896a34399118171001522f9129a400a3472209822b70103e630e971b02356071ab3955c49c02571d91af6039b85cb41004cd5c82,
  0x1781cdb6840a8025c82401a034023189ddaa6789b0940c120149aa111995101643a50880b27a9492994805d1e8c45bd886937e0a5f6967cc251af71099d3c6950c1d95770c00c2a900bdd8e6db42055077334b5a142c86ccd5f116f091df346ecc48e9b0e97c0a3887d722a9f69ce102f16dcf25f42004e5ced1482810c1625031137027aa1e02776a387c0a26a90828c003b91e8a21230184d5212d408e0ba182c4f54245328b4b3c04e4805bb68a454ec405b13a6225ea008a3eddc8c2325a98fa34c485aa20d44517154f801a4d150278d23299db662e00d984e0126a0f0de55018d0012e57208e4680a81120974605c880b47d1c9296451a522f98aa7c8e9b77cd000fa6934546694810af0f013bb4d4200288cca880b094d2917ca1de8f814bf616008a3e9dca3451a42473709bdb932193504731a035e74d931b884a1e02386241b2db95aaaa0e1b022ad779c5b46b688025cae419a0397311b5e74d931b884a1e02386241b2db55b8aa0e1b824ad779c5b48299b96827370cc86531ac1adae8178cbe841d2fabe22de1237662db9e0021ae768ccda66808b804a6d6938eea840a801c8d141200e46a9988db33b6a8e9c82501001c775028e1a022679913f066bb759021380499a5a3995c0e360c52cd16e65cb8d6d7860b2175770cfcdedf970ca677398d0dbb3d41bca1f5c8aa7da738004e5d29a5093018880b12d4687322302e2002a3df0233428034a385bf2f04f5410d202536245328b4b3c04e4805bb666454d11d3cefa33ee991216c4516008a33d3c6446100148e0b8fd228dbcbe052008a3f1f4ec48228857811b54c2d96f0680872ba874bed01133e60d79d36848e212b7e221f2eb95aaaebc1b0220070371a482351a2dc1239b6ce256420542c0340b402a5200208dc690c52c4ef1543bcd64e060880a4b50084c8860b225ea4d523e8528eb73f6162534a8834a145a2d2c480591ef4454ebb68af9a580229114f22c2c8950a1cc84c060800a4f54094d8f013bbd1e400510d264b518fd16fc14a302efb8523df023343b68af9a5a2d2c914c80222a124a2c2e9152a35164e060f8144d539051eee13bc4d8240292d4021322182c8b7b10d26fc14bee14233428034a3b723d30894abb68af9a580229114f11ef42777a9de29026030840a27a888292455b896a31fa2df4294605dfb0b48be5db457cd2c011488a8d1d6e12b95aae3b21b02200702b9046a345e0b4cc1086006c98305ee89e0d32e5cd79d284d10c163884a2202c2dace169854a425361a2daf013abe22ef53b78484c0636e601b2f00c6e4b50084c8ce112182cd14da252a4605bb68a454ec405b13be22decfc14be6f6fbbd28df24f5292532900ba36f08fb9b96827370c3eb9154fb4e7083793767a009cccdd37383a8034cabba7cce18018800a151a094d8021e05eecf013b56726969bb54ce01292818e3ba814704d5088ccad0112202ccf4d21d284405bbe8c474f34e710fae002731372289148239138917c1a05006021e066ee17bb356726969b804ae3ba81470d01133d34440591d3ccb83c485aa00d446969f84c3eb9154fb4e70009cbe5c8a2411c8917b2d06006cc1085ee8cb9735e750c,
  0x13a865364a4eac420022a0341eb409944a7054c9b44c06159d4527153c34012d59980a1110a1edd67f754705f0815c7eab07a7c005503a9c685d175f4157721af9f5cd19912c83ab1482d64c009cbf8af0b01044a013244a8623003ca59a2d3b18a67241848e700f5a0ce22ffa74105709a53d850f362145525c07c1d785f5b162162f3d3d63eb20eac520b593002732c931819a081aa006e3f4a060180149c0012434bbfdd42673969d29a05905641d58a416b26004e646329c07d7afa60b252418330412b0132b2d2eff75099ce5a74a697f195907562905ac9801399298a66b42a0358c2029c15864c4c9254f0d62c7000b3301401eb415406ab03454785e3c04c7504393e486be3b432c83ab1482d64c009cbf867110104c9c1125318409a0cb0d6499579401a555714d5478099781e755c1756a560716d811a1745ea2fe15406ab03454785e3c04c7504393e0c8109d378d500371f8a80c940c03002273983c9e9380024872818c88612b67495966485c86be977fba84ce72d3a5340b208a4e23b431ddc6c58e46644b20eac520b593002732c93180b10b0309ce62b37ca0629c0ccaca09b2504004132731840c3592655e50069555c53551e0265e079d5705d5a9581c5b604685d17a8bf85501aac0d151e178f0131d410e4f80f230c8102c038dc7e313c030026608024866363c8860bc52496023540250309385c86be977fba84ce72d3a5340b208a4e22f3d0ed0c7771b163919912c83ab1482d64c009ccb24c643016216143dbacfeea8e0be102b8fd560f4f800aa07538d0ba2ebe82aecac0e2dae8f0133aab0a00d29c15fef92aad18c206193132490700822500992254311801e52cd169d8c41033b25801f5ebe8667f90d7c5e7a3bb8cfae653c357f1962c7233225907562905ac9801399624cc8602c42c36a982a95829c0c9701e9b5817d540053260c053828206a831b9fa3c2f1e0263b541ca22435f1da19641d58a416b26004e5fe327c8206e3f1aa0c18018f0bc16448ed5248307f4324700199fd24184aa924f6a32c6cc2c67b0a1eb492caf20c9096a15e71e5ec616f1504902435f4bbfdd42673969d29a004e562900818d946764c8860c00fc9602bf7d8024cbc4a991481031b28cec9910c1801f92c057efb4a0624f6a32c6cc2b72d584b2bf8c0ba3753810aa03558f0be3a82499fc650c7fd9d2eff75099ce5a74a68f6e55bc557b188bc865a8590d7c0139832c5214172096643271cea63586b5d2182c0b00e16d670b4c2a5239b6cd0634205506a80c969982165a9193064f190365e018dd9c2268a425f4240bc61f5c8aa7da738004e5ce5a194c6b133a0c3058e412c2dace1699a2e6af2e87808e39d074c4d6ba05806152a9b82473541c5b40097439061a0c00950040e9883e5d6b08d5c1c6ace5571270095cad536044d2d6850b21b5871d02603299b85b2de35b455aef004ba1c833986950040e9883e5d6b08d5c1c6ace5571270095c740980ca66e16cb78e41237954280372b543254360455aef38b68d6d14118cd2d6850b21b2e0b964012e8732d001a0129038ab892b4b8e01287008e59d87cc6d811b55b86e091c5c130194cedae3b235ec0af,
  0x1093867e6f6fcb818cf9b42eb4009ab99047206085972e64962182c0a00e1ed80c950d81135b51c42572c519b08570b5440a690e2175a004d5c0dc6b208e4680b0e00a2332894d8880b3c04e874a3b520440593d4a494ca402e8f4622dec4349bf052fb4b3e6128d7b884ce9e34a860eca10b24b014018646c060000c74d411b365ed99dc3858e412c35aee3babbe68474d814706ab734045154fb3e6d0bad0026ae06e359a482391a02c3811b6676d51d3904a020038eea051c34044d316b767ae8133ade6af7801c6c840a86296816835dba7009001cce067208e46e348f046d99db54c2e41286808e389874b8ac0e2ae1eda1237e641f30001c0dc6b34d5c2d064c864693acc4340097429ccce411c8181542bcd02d975098dc1274d0ce2e0004c5cc823906878d59c81470e0b734044d30528e10cc10b24b0031a0500619bbb2e5c6b6bb767b0c163a04d0facbae8817bb002670a733390472340302c8b512252a4e06118164b519152e8c0ba451a420521de83f48be052fb8523df0a00d27ccc4d539051e2335bb84eed343f69b1416bc66a494e001a6a20502c8e9822a511d6f4305912f545999f42912015f3091099c00fc4f9309022332611c172302d228d22a50840a435c882927d0a5f30946bdd3c1a509a096a61fa38929c7ed36282d003b5a6a23402c8a9723a551971440590ef445999f02912015f70a119a0426a25a9800fc76a849068b892d4c21352352e874a3b04e4405bbe8c474f4485aa00d445169f4d12538f19a80228d3510b68b1016bb04f13a63bcd6fa148880afd7b094cc8a4d3e6122133bc66a008a34d3e9a4990918fc14bbe8cfb7ac485a880b4453a874a11016474c2382e915293934494e235eef98480228d34fa2934952302d101622a750ea0880b4940c89d189aa77709dda9024a71e33500451a68a27269284405a182c474f2254312169301911a292d4c008a3b5144e2424048df9936e1ed2112a838d1baab626e212b968332194c686dd9eba04ceb79abde0840ab85a681680025ce667208e4693a840cace339e254311801e524f169181c02099398c2061ac8a00d29ac0224a4d0653b0596cb1741e5bc9cc6ca910c24b0193915281806005267f048f464f97f33533035206d52c32aaacc07562c71731653c345e7a05905641d58a412eff75099ce5a74a696b26004e4b407189e05a46330401c0232b382250950c6527313018566f0992c5271179e8c6ca96cb1741e5bc9e443092c052818499fd2eff75099ce5a74a6a4e4506004123d193e5fccd0590573165907562905ac9801394ec145f1faac75d700151e82903a81fdd50815c1d78580715e1721af9f5cc5b5bc1690f2143dd8c603abd63eb20eac520b59300272fe6681c5a7618920c41009008cace08942543196c441eb428ae8af0b7fbe6532a198f56c1e04005772933b301a45931d41641179e8eee35cc59641d58a416b26004e4c0750716d74595b1e0265e079d5585d54800ec602b145740e2dae8b3693c04ceaac28444af0b7fbe4667f490612b01920c0a70591c9d326d5b0784c065dcb05675963352eff75099ce5a74a6852713bb8d4f0d5cc59641d58a416b26004e64c60,
  0x18c0ba36c02d5a20ee93e05207563fbb6402f8e990c36b8fd793a6f9b0cc540629db26b248bc84f6e5139c0527432b3a725a004b256b132c31ff5419a08012c8eac4c8143dbacfae98e0be0c2990d5a1350810aa02562c8e0ba5c8f8e9fe27198f410014ac041644920c0a6b391c9d88205b079ef2063c7577173fb9cf2e41ea1c1a420049984b85a848c3044d58d4c1b2a0354ac128aa5530e29acd882063c7400c25a974245c8837048ac0bb7e641f3001c72d22f81476d611b55b86e091c5c130194be84db9e3984ceb799cdb6840aa0cb8cd97c38590dadb466ed99dcce821529205a10b6b1a0226d6a8026ee8729a82e590b00d94210c8d99306030013c64018dd9c228aa7c00d26833028042f88daadc6b8ecdc1202000e657038d830030b965942164c193c64018dd9c228aa7da65838b69b33b0a949a33766cbe1c2c86d6e16d634044dad5004ddca83351702e1f3001c72716d2b5de0072b4d066a2c05dc8160f9800e3969089a20b99d11bf3e708e9d42674bc95aef38b68d6d141015cefd49062175a67cd92e819a0cc6c089bd786a839c968011f4a0c874d5720e8d81197cfcd2d335b45d2f241015cefd490612e811b0206a839a0ce6f5e9c968011f70a50643a5d9581d041596c520084419ec5c2c0a57c56074585c5b14c66a507a7bde411b9180202b52e160ad447509a643273bf6620c49062175a4ba0668331b0226f5e1aa0e725a004ba3ee872250d4321d034a2ac2aaace8133003ceeb92fad800782e164a438143ce90f562c10565e07c257a615b8020cf62e16c533f970c9c01698831ca170f9800e3969089a20b99d11bf3e75099d2f256bbce2da35b45040585d699f369a0ce6f5e73bf63c2f4906242844ba046c081a9f474098ed5072889c96800ff4a0f0642701864ae171a9c82404001bdb8031d35046d731070081b2d854a4aa0e1a022d99dabe286d6a801caac381a83c060b8d42c03020002a52018e8d0386a08db2de0c95ce41237b7daf3a970c9c425988300e39004ca14e47034ce06a0b379b00b39049c33f37b7e5c3298831cb1457071570f6d091bb31004ca14de68ab0e06a05844dad834b4e1c2c700961b5871d00013185390d40c11b5e74d530b884a1a02396281f2eab838ab87b6848dd98874be0070379b0d15602e7f2e19382dd31ac1adaf0c1643c16cb83a80d29f02bbe68dd9891d36d0114553ed32b2addc69682002b3370b65bc856d864ae720633e6d0bad0026ae64101406152c05ca6c8109a822cd979b5b00087b28d018058144665129b110167809d0e9476a40880b27a9492994805d1e8c45bd886937e0a5f6967cc251af71099c01147727c8c05299a82216019b5b0151a438580200436b0051dcc064d611cbe7ed59cb8078e31c01c720099429b0d3551a030560001476031a3585a1401b76201729ab0386a08abe286d6ab904a071c801c4e069aa8d0181e1602803640842e3565cb80800860b0063a87b61a82336045af3a35b500e3966c21440a00429c6d8699a0303810b2e5cc92c430581401c3db0192a1b0226b6a3884ae58a2b838ab772002acd84215e6a2053a84cd2113a67ad198ab620dc1c1a478d76e85cac70,
  0x1a04282d30194cce0071cb3610a2050025d0c7234ce06a0500c2e590c951942136045932d34b582a55850b0dc1287d64e6e1004ce18cc381a8e0133aae0eead2b038a40d2dadcaaab3003cba6d3cb91ef20004116a5e2c140da2b83d2612bd7a0a0b40e79b10aeb500411ec5d2c1b4329981a7562a40d9501aa76114d540054268be500da924f6a5ec616f15004b1629532140041324044a03003ca8622d3b4a65462082dad46764c9860c03348c8608008bcf40b2083c9325808347e36040d500942780258b3320c8906b3fbb6402f8ed522f5182d39fc695a93e3e3a004b128641913d7b081596ad061b5c1dd29d259f02812b314ed87b72ac03ab33626cd6009645a08b43f190d62b84d2a0ebc7b0a0b00e79b10aeb52e1a0b6c08d0b930678cc89eb1f53c34eee3149c4012c8b411669a360ae0ebc84d28b00e7b0a0b6c079b10aeb58d0b8b86a8cc89eb1f59075626b63938240229ac0224a07924012c8b411689b3f190d6bd840acb56883ba4f81430dacf6e529ac13a4b09008224a07924012c822c5367e321ac1c575c1647074099e55c540696d8051594685cc21046644c58e1ddc6008b319665c291a81c575c1647074099e55c540694564c21031c9c120114d601125268ce993417588f2143de945b5ec205707a7c15d100151e82903ab1fddb2017c76bb3419cde4af58fb1638a7869f5cc77718a4e2b20eac6180f24ce4b40096479fcb4191a4632939cacce26030acde9c0c83c92009626930283384ceab83cab8ac0e2a034b2b629aa8bc0f30b0d501b52c0ca2af0029932762e168d03092ca24f6a5c0796f2a940c6566791961364f7f89d77171ea1c5672069081e498f8e8012c5aa50c83227865326d4e92c4c0609008527408940012b4d0a81c67040dd02351f258300a00a4e000921802469419030b0143dbacfae98e0be0c2990d5a1350810aa02562c8e0bac15206d4f0429ac0f2e43fb9d530e7bc80011e7f2d5364f0a1edd67d74c705f0614c86ad09a840854ff138cc891f33a54cd012b164705d60a9036a782268329d25848c25359c8e4ec4102d83cf79031e3ac18d2ee2ea9871fdce79720f50e0d212d03ab32c2c4cab9959959d2a18ca49ec32626492009603c923093c0a4a444b0601401499fc123d00489283306110880a00c9060091ec9e04321d25830937eb980b3419cdebd392d002451f4a030ce1033b30c6c7930c1781f92c057efb00489809532198287b759f5d31c17c185321ab426a102153fc4f1f1d0ccfe920c255f6be0fc04acbd6396470620825e046766498c25d2e0f50e79721fdcec18d3de405359b1040c78e80184b85a99024615d14168610595d7d161746ea709a84085501aabfd111e178e01321420f4fc36040d500940c24dfae6028cccc977e3003ebd63988211dae99cf134198c00f3792c6644f58fafe3277718ed0c2f3d02c822d234e4b400599901e5815c1691075e3c85058073dd8c5b5b80210f430958161672961a4226882e67446fcf9d42674bc95aef38b68d6d1410159f3685d68013573014652f9fcc418e00b002650a7234ce06a0b2924e454a0601801499fc123d002f12c6419828cd4e820adfc2a84af60352,
  0x10892a342e4d1b2332207924012c8b4116658290289cc635048045d54844945009a68d917a8bf85501a7c1857090d40d143c048ed0c53552c83a5e0b2c42b050bad406393e0c8140f24802586401afa2c6b2b038feea2daf56a032cad8bc168285c012c8499035558f0be002a90bb6068a3f05078093eb9876865907562177fd38f6e81c9f23a82190296a03004b20a640bd4a00128c0b8feed8db02402f2d03a3f5e2cda66c3329db26b248bc84eae28ea08640a2baecc21779d22725a004b20ab13205eca1325ca0629cb5cacca2d3cac03ab38fbd050f7632d40600963c8c8610b808264e089298c204d19d86b24cabca01662c705271590756215079256a03004b208642f059605206a68ce5555a64d0600797588f2143de945b5ec205707a7c0054ffa8c582629389ddc6a786bd63f03450f0123b432c83ab10aad406393e0c8140096410c85e280597074099581c7957165785406c18565b6014d6109754685c9a361f8d67771c6644b20eac42ab501802591682190a01317c7ebd2176cd8667e35cd6491790c750432052d407392d0025904589902a6d2c80cbe1b82848a2044d9b85006139ce503195cad701e5bc9e440c80a2474098dc8d8f1d5dc5d530e3fb9c7a87159c81e491c9f23a8219028012c5a990062f90d5a3eec810a8f8147fd38f6e8004720b003f048da5901c6e4600824016a5e2804488953303484c18d00244b5320cc186d2f86ca2042c80e0ae83d05203553ebb23c2f8ed7668339b801366e140184e73940c6572b5c0796f279119a372363c75831a5dc5d530e3fb9c56725a07562505992242841b021d2fe1aa01284f07926725a004b0c83205008224d0992d88204e06586b24cabc00c64d1441c04153fea303a84585d0815c657f075e002350480164061c56c415e5d6e0903c046dcc0365e67089a639030003a62028ec06346b08c28036cb7832573906a603297cfdab397003156ee37b64d2d040055c6d441b442e533502a67446fcf90af375099ce2168cdc01377400024732b9c5ba181e3585ad21133e60da1237620ac0e2be28e412801c4e06f341546e3403006171a864ae042f9c824d30b1c5b4820aa05a015291a022cd979b5b10e1642eae6f6fcb814e50bb466f0dada15e6df9f4ce88ea1339c42009bba0d40a3107008d61187cbad96f2b838720d2b6208354370490f6c064a8db9806cbc031b9b022d59caae24ce111a5ace012b4c150a0638e8071704c06400994ba18e672379a06a050ca6759988321c2c85b58d0557285cd6360d978063767089a62197d0902f168cde1b5b004ddd0e710aa21ed80c951046336044d636004b900680d008aadc37049a82338b81ae3b980c8080099d05b33b038d9c8250c00dc2d30a948e6db3418d081571b5106d10b94c012e401ac34021b048e2e037b7260326a08e67416ccedae6272094380470c48365b550715ef039b6d081571b5106d1350855b106e091bf320f98102f16dcf25f42004ddd0e769885ad0a161a0230fac9b5a532192102b317020db470053942f0dada05e32fa10026ee873b4cd42111b65bcd71d9c82404001bcaa031a05006172c864a8d59cb28426c08b804ac9969a5ace3,
  0x14a804011f05040ce0e32824006204bed7c010025402c85f00400650487d82135e80400be00be92401002f402019282866040024802112f86ca2044d9282002079185807179dcc80c8284a02891d0263a821c9f168005483d8e150981862033f82c7a05000cc08ca91030c4105a000ce0e00190660c23840042e0383c982d3b308c262082e650656584c0c3101ad00067070024a0a0897c36510226c94100103c8c2c038bcee6408415d063639e828bc0fc06aa7d762fdf71e052501a0d00b04267f0599c1c310184c0cc70aaa41eb40000248921900640b400001ee168ead000006385634b4000018213872d000005483dceb400000fe0b722d000003c8210eb4000007a053dad000001880c84b4000001a010c256029709c90612393c9c8ab60f03002bf8cae62c0b20ac83ab10024cfe091e8c806bb0780168001849e05236525830620849650957d99590b80f2f800b78a99c1cbb078016292000041a45058fa4c301a0224b281ba11701e902156f1504901601d59c966c339a816470073bf5240b9c96a58035d83c00b41900c1035b10dd02b00ea5830b38ca55f6be05cb006005a248640b153fd1101aa8e0131e050f4fc0d1f8d81125808d500940c25c270305c8e4eb60f2e62c3b432c83ab1002ec1e005f2d1243205840cacb31b1e48305e07e4f0260bf0ce0e004897c9709c44a2ba3082caebe8b0ba375384d40eee37ac7e33229600c01035982e592c01801760f67cb0060033838a32c01800260621c88600800c9e520d1fae83c36042e62c0b208d506b20ec78d2b1860cc1eb5073fe9d04032de552818cad9d256599006009600eab1e17c00552176c0d147e0a0f0127d730ed0cb20eac4011d4124cfe393e2fd9064019edd0ffa74100cb507002583307bf92818740012efc9b0cd801f9ac917b189c96800be58a4800898004874098ea08727c1902926fa8fbb1781f3e051831a3fb9c7a87069097ec892b2cc8033dba20806004b16a0eaec705f3419c850937000d810e97f0d5009406ce4b4009247924320602abb1c17cd06721424dc0036043a5fc35402501a333e0e0131faa8ed13000897c36510224df49b372f03e280331e3ac18d2a61c3d438ace40d212d0140f24afd91256589ce72818cad9c6401ce4b400964100c3093c0a46584b06001244a248640c068206a83199f23c2f1c02643561ea2a042a80d3e0c2b848346e3f060041243910c23b5d93ca53a6f9a0cd741e1501a6f257ac7d8b1c5cc594f0d3bb8c7686149c4164159075ff5158c84aebe8b0281e4992b2c4e735bcaa503195b38c8039c968012c822d0142061ac98e4e28034240229ac0224a2aaad34193003d32682eb10beb6790a0b00e7bd28b6bd00425e8c453270ec5607034020d2282c7d26180d01123800ccfe920c0dd08957f4805ee80025df91f764d866c00f9f0291d324d648bd8c1edca09202c03ab309bde947f754205707052fd91256599007392d0025916822d0144e631a824022eb10a6b008929e4284d1b1eb1f07924012c8b411ecb309ac0a40a4d1b1641d5884cb2bc004b22d07822d014c67b0a0c11b79c78c8032caf1eb49004b20eb1099a8bab563938ac0e09008b6c0,
  0x10a1fc167d009ec0000003ae3800001ec00e983004007d008be3e0a90800011c000a4b2027b858ba0384804010600d5a0400004840150810000109008a9fe018080001020015968002e80cb2020040400383c820ba03298080059012cd88020014c042063855860200310045c5a000260661808005d019301c020030c04020981822030003804471700c00110181c620316810002e019d8c409000b408271e81466044a80400ff008e86604]

theorem accepted : checkW (cnfC 3 52 E0) fk 9 words = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_27619

open PEqualNP.Outside.L_lib_27619 PEqualNP.Outside.L_lib_27619.Chk in
theorem PEqualNP.Outside.L_lib_27619 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 3), (0, 34), (0, 35), (1, 8), (1, 29), (1, 48), (2, 7), (2, 25), (2, 32), (2, 49), (3, 17), (3, 18), (3, 33), (4, 28), (4, 34), (4, 35), (5, 22), (5, 26), (5, 39), (6, 25), (6, 29), (6, 49), (7, 16), (7, 29), (8, 9), (8, 24), (8, 47), (9, 29), (9, 42), (10, 23), (10, 39), (10, 41), (11, 22), (11, 23), (11, 34), (11, 45), (12, 22), (12, 23), (12, 39), (13, 15), (13, 19), (13, 25), (13, 32), (14, 15), (14, 19), (14, 43), (14, 46), (15, 27), (15, 40), (16, 31), (16, 48), (16, 49), (17, 21), (17, 37), (17, 44), (18, 21), (18, 35), (18, 50), (19, 29), (20, 29), (20, 43), (20, 47), (21, 28), (21, 38), (22, 41), (23, 26), (24, 31), (24, 38), (24, 48), (25, 27), (26, 33), (26, 41), (27, 29), (28, 36), (28, 37), (29, 30), (29, 31), (29, 32), (29, 40), (29, 46), (29, 51), (30, 48), (30, 49), (33, 44), (34, 36), (34, 39), (34, 51), (35, 37), (36, 38), (37, 50), (38, 50), (39, 45), (40, 43), (41, 45), (42, 43), (42, 46), (42, 47), (44, 50), (44, 51), (47, 51)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  exact checkW_sound _ fk 9 words accepted (col_sat 3 52 (by decide) E0 col hcol)
