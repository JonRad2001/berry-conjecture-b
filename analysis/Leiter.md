# Das homogene Vergleichsproblem mit unsymmetrischen Schritten

Für Jonathan Radeck durch OpenAI Codex am 30.12.2026. Hilfsresultate für [Linear.md](Linear.md), Papierbeweis ohne Lean-Prüfung. Das homogene Vergleichsproblem und seine Vorzeichenordnung bei gleichen Schrittlängen stammen aus [Rishi Popawalas Schritt 25, Lemma G](https://github.com/Rishi0507/berry-bandit-conjecture-1972/blob/aa2359eb77098d6e927df427e6f201503f664d49/PROOF.md). Wir brauchen zusätzlich quantitative Schranken für seine Steigungen. Benutzt werden die klassische Wiener-Hopf-Zerlegung für Zufallswege und Leiterhöhen, also die Sprünge von einem Rekord zum nächsten. Die benötigte Zerlegung wird unten durch Spaltung am ersten Maximum hergeleitet.

## 1. Aussage

Es sei $0<\kappa\le1/2$, $\kappa\le p\le1-\kappa$, $\sigma=\sqrt{p(1-p)}$ und

$$
 \Pr(\zeta=a)=p,\quad \Pr(\zeta=-b)=1-p,\qquad
 a=(1-p)/\sigma,\quad b=p/\sigma .
$$

Die Inkremente haben Mittel null, Varianz eins und sind im Betrag durch eine Konstante $A=A_\kappa\ge1$ beschränkt. Sowohl $a$ als auch $b$ sind mindestens $1/A$. Konstanten hängen nur von $\kappa$ ab, sofern nichts anderes angegeben ist.

Für $\alpha,\beta>0$ sei

$$
 (\mathcal T_{\alpha,\beta} f)(z)
   =\mathbb E [f(z+\alpha\zeta)]^+
    +\mathbb E [f(z-\beta\zeta)]^- ,
 \qquad [w]^+=\max(w,0),\quad [w]^-=\min(w,0).
$$

Setze $d_0(z)=z$ und $d_{h+1}=\mathcal T_{1,1}d_h$ für $h\ge0$. Alle $d_h$ sind ungerade und streng wachsend. Das folgt wie bei Popawala durch Induktion, denn im positiven Bereich liefert der eigene Erfolg einen strikt wachsenden Beitrag und im negativen Bereich gilt Symmetrie.

**Lemma.** Es gibt ein ungerades, lokal Lipschitz-stetiges $C_p$ und für $1/2\le\alpha,\beta\le2$ lokal Lipschitz-stetige $Q_{\alpha,\beta}$ mit

$$
 Q_{1,1}=C_p,\qquad Q_{\alpha,\beta}=\mathcal T_{\alpha,\beta}Q_{\alpha,\beta},
 \qquad\operatorname{sgn} Q_{\alpha,\beta}(z)=\operatorname{sgn}z.       \tag{1}
$$

Die rechtsseitigen Steigungen von $d_h,C_p$ erfüllen für $z\ge0$, gleichmäßig in $h\ge0$,

$$
 \begin{aligned}
  c\le d_h'(z),\,C_p'(z)&\le C,\\
  |d_h'(z)-1|+|C_p'(z)-1|&\le C\,\frac{\log(2+z)}{\sqrt{1+z}},\\
  \sup_{0\le z\le D}|d_h'(z)-C_p'(z)|&\le C_D(1+h)^{-1/2}
                         \quad(D>0\text{ fest}).                    \tag{2}
 \end{aligned}
$$

Für $z\ge0$ setze $\lambda=\beta,\ \nu=\alpha$, für $z<0$ setze $\lambda=\alpha,\ \nu=\beta$. Der Rest

$$
      e_{\alpha,\beta}(z)=Q_{\alpha,\beta}(z)-\lambda C_p(z/\nu)       \tag{3}
$$

hat Betrag höchstens $C|\alpha-\beta|$. Er hat wie $Q$ eine beschränkte Lipschitzkonstante in $z$ und eine Lipschitzkonstante $C(1+|z|)$ in beiden Parametern. Für $z>4A$ ist

$$
 \begin{aligned}
 \mathbb E e_{\alpha,\beta}(z+\alpha\zeta)&=e_{\alpha,\beta}(z),\\
 |e_{\alpha,\beta}(z+\alpha a)-e_{\alpha,\beta}(z-\alpha b)|
       &\le C|\alpha-\beta|/\sqrt z .                               \tag{4}
 \end{aligned}
$$

Für $z<-4A$ gilt die gespiegelte Aussage mit Schritt $-\beta\zeta$. Sämtliche Differenzen in (2) liefern durch Integration die entsprechenden Lipschitzschranken.

## 2. Die Spaltung am ersten Maximum

Es sei $S_j$ die Summe von $j$ unabhängigen Kopien von $\zeta$, mit $S_0=0$. Setze

$$
 \tau_+=\inf\{j\ge1:S_j>0\},\quad
 \tau_-=\inf\{j\ge1:S_j\le0\},\qquad H_+=S_{\tau_+},\quad H_-=-S_{\tau_-}.
$$

Zunächst werden nur endliche Zeiten gezählt. Für $0<r<1$ seien

$$
 \mathcal A_r f(z)=\mathbb E[r^{\tau_+} f(z+H_+)],\qquad
 \mathcal B_r f(z)=\mathbb E[r^{\tau_-} f(z-H_-)],\qquad
 P f(z)=\mathbb E f(z+\zeta).
$$

Ein Tildezeichen über einem Operator kehrt die Richtung der Verschiebung um. Alle diese Mittelungen kommutieren. Mit $k_\pm(r)=\mathbb E r^{\tau_\pm}$ gilt

$$
     I-rP=(I-\mathcal A_r)(I-\mathcal B_r),\qquad
      1-r=(1-k_+)(1-k_-).                                          \tag{5}
$$

Zum Beweis zerlege jedes endliche Wort am ersten globalen Maximum der Teilsummen, einschließlich der Anfangssumme null. Der Präfix endet an einem strikt neuen Maximum oder ist leer. Der umgekehrte Suffix endet an einem schwach neuen Minimum oder ist leer. Umgekehrt ergeben zwei solche Stücke genau eine Zerlegung. Die strikten Rekordzeiten des ersten Stücks bilden unabhängige aufsteigende Leiterschritte, die schwachen Rekordzeiten des zweiten Stücks absteigende. Deshalb ist $\sum_{j\ge0}r^j P^j$ das Produkt der beiden geometrischen Reihen in $\mathcal A_r,\mathcal B_r$. Dies beweist (5) bereits als formale Reihenidentität. Das mögliche Atom bei Höhe null wird dabei nur auf der absteigenden Seite gezählt.

Der formale Logarithmus der inversen Identität trennt auf der rechten Seite strikt positive Verschiebungen von nichtpositiven. Durch Zählen ihrer Gesamtgewichte erhält man

$$
 -\log(1-k_+)=\sum_{m\ge1}\frac{r^m}m\Pr(S_m>0),\qquad
 -\log(1-k_-)=\sum_{m\ge1}\frac{r^m}m\Pr(S_m\le0).                     \tag{6}
$$

Hier und unten benutzen wir zwei elementare Binomialschranken,

$$
 \sup_x\Pr(S_m=x)\le C/\sqrt m,\qquad
               |\Pr(S_m>0)-1/2|\le C/\sqrt m .                      \tag{7}
$$

Für die erste reicht die Stirling-Formel am Modus der Binomialverteilung. Für die zweite sei $k=\lfloor mp\rfloor$. Paare die Massen der Erfolgszahlen $k+j+1$ und $k-j$, $j\ge0$. Für $j\le\kappa m/3$ ist der Betrag des Logarithmus ihres Verhältnisses höchstens

$$
 C\left((j+1)/m+(j+1)^3/m^2\right).
$$

In der Summe der Logarithmen der Quotienten
$\frac{(m-k-l)p}{(k+l+1)(1-p)}$ für $-j\le l\le j$ heben sich die linearen Terme in $l$ auf. Die konstanten Terme kosten $O(1/m)$ pro Summand und die Taylorreste $O((1+l^2)/m^2)$. Die absolute Massendifferenz ist höchstens die größere der beiden Massen mal dem Betrag des Logarithmus. Mitteln gibt $O(1/\sqrt m)$, da das absolute dritte zentrierte Moment $O(m^{3/2})$ ist. Dies und die exponentiell kleinen Ränder folgen aus Hoeffdings Schranke für beschränkte unabhängige Summanden. Endlich viele kleine $m$ sind durch die Konstante abgedeckt.

Somit sind $1-k_\pm$ nach (6) jeweils zwischen positiven konstanten Vielfachen von $\sqrt{1-r}$. Insbesondere sind beide Leiterzeiten fast sicher endlich. Für $r=e^{-1/m}$ folgt

$$
     \Pr(\tau_\pm>m)\le C/\sqrt m,\qquad
     \mathbb E\min(\tau_\pm,m)\le C\sqrt m .                         \tag{8}
$$

Beide Höhen liegen zwischen 0 und $A$. Ihre Mittel $\ell_\pm=\mathbb E H_\pm$ liegen wegen der möglichen ersten Schritte oberhalb einer festen positiven Konstante. Für

$$
 B(r)=\frac{1-k_-(r)}{1-k_+(r)}=\sum_{m\ge0}B_m r^m
$$

gelten

$$
   \sum_{m\ge0}|B_m|\le C,\qquad
   \sum_{m>h}|B_m|\le C/\sqrt{1+h},\qquad B(1)=\ell_-/\ell_+.         \tag{9}
$$

Denn die Koeffizienten von $\log B(r)$ sind durch (6), (7) von der Größe $O(m^{-3/2})$. Beim Exponenzieren liegt in einer $j$-fachen Faltung mit Gesamtindex oberhalb $h$ mindestens ein Index oberhalb $h/j$. Die Summe der Absolutbeträge dort ist also höchstens $C^j j^{3/2}/\sqrt{1+h}$, vor Division durch $j!$. Die letzte Identität in (9) folgt durch Anwendung von (5) auf die Funktion $z$ und Grenzübergang. Genauer gilt $(1-k_-)\mathbb E[r^{\tau_+} H_+]=(1-k_+)\mathbb E[r^{\tau_-}H_-]$.

## 3. Stationäre Lösung und ihre lokalen Approximationen

Schreibe $T_m,L_m$ für die Summen von $m$ unabhängigen Kopien des Paars $(\tau_-,H_-)$, mit $T_0=L_0=0$. In Formeln mit $H_+,\tau_+$ seien diese von der absteigenden Folge unabhängig. Die erwartete Zahl der $L_m$ in einem Intervall der Länge $l$ beträgt höchstens $C(1+l)$. Nach dem ersten Eintritt genügt es, $\lfloor l/b\rfloor+1$ Schritte der Höhe $b$ abzuwarten, die bei jedem neuen Versuch mindestens Wahrscheinlichkeit $\kappa$ haben. Diese Begründung gilt auch bei möglichen Nullschritten.

Definiere

$$
 \begin{aligned}
 P_{\alpha,\beta}(z)
 &=\frac{\ell_-}{\ell_+}
    \sum_{m\ge0}\mathbb E\min\left(\beta H_+,(z-\alpha L_m)_+\right),\\
 Q_{\alpha,\beta}(z)&=P_{\alpha,\beta}(z)-P_{\beta,\alpha}(-z),
 \qquad C_p=Q_{1,1}.                                                \tag{10}
 \end{aligned}
$$

Alle Summen konvergieren lokal gleichmäßig, denn für festes $D$ gilt $\Pr(L_m\le D)\le C_D e^{-c m}$ durch die eben beschriebene Zahl der Schritte der Höhe $b$. Die Formel ist positiv für $z>0$, weil der Summand zu $m=0$ einen positiven Wert hat. Die Lipschitzkonstanten folgen durch Vergleich der Summanden an nahegelegenen Stellen. In $z$ tragen nur die $L_m$ in einem Intervall beschränkter Länge bei. Bei Änderung von $\alpha$ kommt dort höchstens ein Faktor $C(1+|z|)$ hinzu. Bei Änderung von $\beta$ sind höchstens $C(1+|z|)$ Summanden im Erwartungswert relevant. Dasselbe ergibt sich durch Mittelung der stückweisen Ableitungen. Für $z\ge0$ vergleiche nun $P_{\alpha,\beta}(z)$ mit $\beta P_{1,1}(z/\alpha)$. Die gesättigten Summanden stimmen überein. Nur $L_m$ innerhalb beschränkter Distanz von $z/\alpha$ können beitragen, und die Differenz je Summand beträgt höchstens $C|\alpha-\beta|$. Dies zeigt die Behauptung über (3).

Bezeichne die ungewichteten Operatoren aus (5) bei $r=1$ mit Index für die Skalierung der Schritte, also $\mathcal A^{(\alpha)} f(z)=\mathbb E f(z+\alpha H_+)$ und entsprechend für $\mathcal B^{(\alpha)},P^{(\alpha)}$. Dann gilt

$$
 (I-P^{(\alpha)})P_{\alpha,\beta}(z)
   =\frac{\ell_-}{\ell_+}
       (I-\mathcal A^{(\alpha)})(I-\widetilde{\mathcal A}^{(\beta)})z_+ .
$$

Denn in (10) hebt $I-\mathcal B^{(\alpha)}$ die Summe über $m$ bis auf $m=0$ auf, und (5) gilt im Grenzwert auch bei $r=1$. Für die gespiegelte zweite Hälfte steht rechts derselbe Operator auf $(-z)_+$. Die Differenz ist null, da zwei solche Differenzoperatoren die lineare Funktion $z$ vernichten. Das beweist (1).

Für $z>2A$ sind $Q_{\alpha,\beta}$ und $\beta C_p(z/\alpha)$ gewöhnlich harmonisch für die Schritte $\alpha\zeta$, also auch ihr Rest. Für $z>4A$ mittelt man von $z+\alpha a$ und $z-\alpha b$ noch $\lfloor z/(8A)\rfloor$ Schritte, sofern dieser Wert positiv ist. Die beiden resultierenden Binomialverteilungen sind um genau einen Gitterplatz verschoben. Die Summe der absoluten Massendifferenzen ist wegen der Unimodalität höchstens das Doppelte der größten Masse. Wegen (7) und der Schranke für $e$ folgt (4), bei beschränktem $z$ durch Vergrößerung der Konstante.

Für das zeitabhängige Problem setze $D_+(z,r)=\sum_{h\ge0}r^h[d_h(z)]^+$. Als formale Reihen gilt

$$
 D_+(z,r)=
      \frac{(I-\mathcal B_r)^{-1}(I-\widetilde{\mathcal A}_r)z_+}
           {(1-k_+(r))^2}.                                         \tag{11}
$$

In der Tat ist die rechte Seite auf $z\le0$ null. Wendet man $I-rP$ an und zieht die gespiegelte Gleichung ab, so bleibt nach (5) auf der rechten Seite

$$
     \frac{(I-\mathcal A_r)(I-\widetilde{\mathcal A}_r)z}
          {(1-k_+)^2}=z.
$$

Dies ist die Rekursion von $d_h$, weil der positive Teil nach der Vorzeichenordnung genau auf der positiven Halbachse steht. Die Koeffizienten sind dadurch eindeutig bestimmt.

Mit $U_r(z)=\sum_{m\ge0}\mathbb E[r^{T_m}\mathbf1_{\{L_m\le z\}}]$ ergibt die rechte Ableitung in $z\ge0$ nach (5)

$$
 (1-r)\sum_{h\ge0}r^h d_h'(z)
   = B(r)\left(U_r(z)-\mathbb E[r^{\tau_+} U_r(z-H_+)]\right).          \tag{12}
$$

Die rechte Ableitung darf an jeder Stelle genommen werden. In jedem einzelnen Summanden ist die rechte Ableitung von $z_+$ der Indikator für $z\ge0$, und in (10) gibt die lokal endliche erwartete Zahl relevanter Summanden eine integrierbare Schranke. Für $0\le z\le D$ sind die Summen der absoluten Koeffizienten der beiden $U$-Ausdrücke beschränkt. Ihre Reste oberhalb des Index $h$ sind $O_D(1/\sqrt{1+h})$. Tatsächlich erfordert $T_m>h$ mindestens eine Zeit $\tau_->h/m$. Nach (8) kostet dies höchstens $C\sqrt{m/(1+h)}$ je Wahl der Zeit, während die übrigen $m-1$ Höhen unabhängig davon höchstens $D$ ergeben dürfen, mit Wahrscheinlichkeit $\le C_D e^{-cm}$. Mit einer weiteren aufsteigenden Leiterzeit gilt das gleiche Argument mit $m+1$ Zeiten. Nach Summation und (9) gilt die Restabschätzung damit auch für das Produkt in (12), indem man beim Falten die Grenze $h/2$ benutzt.

Die Summe der Koeffizienten von (12) bis einschließlich $h$ ist $d_h'(z)$. Der Gesamtwert bei $r=1$ lautet nach (9), (10)

$$
 C_p'(z)=\frac{\ell_-}{\ell_+}
              \big(U_1(z)-\mathbb E U_1(z-H_+)\big).                 \tag{13}
$$

Das zeigt die lokale Konvergenz in (2).

## 4. Steigungen in großer Entfernung von null

Wir zeigen zunächst

$$
                 |C_p'(z)-1|\le C\,\frac{\log(2+z)}{\sqrt{1+z}}.      \tag{14}
$$

Setze $F(z)=U_1(z)-z/\ell_-$. Die Funktion ist auf $z\ge0$ gleichmäßig beschränkt. Die erste Zahl $m$ mit $L_m>z$ hat Mittel $U_1(z)$ und das Mittel der Summe an dieser Stelle beträgt $\ell_-U_1(z)$, durch Summieren über die vor dem jeweiligen Schritt bekannte Fortsetzung. Der Übertritt liegt zwischen $z$ und $z+A$. Außerdem gilt $U_1=PU_1$ auf $z\ge0$, denn $(I-\mathcal B_1)U_1=\mathbf1_{[0,\infty)}$ und $(I-\mathcal A_1)$ vernichtet diesen Indikator auf $[0,\infty)$. Also ist $F$ dort ebenfalls harmonisch.

Für große $z$ mitteln wir nun von $z+a$ und $z-b$ aus über $m=\lfloor c_0 z^2/\log z\rfloor$ Schritte mit einer kleinen festen Konstante $c_0>0$. Dabei stoppen wir beim ersten Abstieg unter null. Auf den gestoppten Endwerten ist $F$ beschränkt, da höchstens $A$ unter null erreicht wird. Nach Hoeffding und einer Vereinigung über die Zeiten ist die Stoppwahrscheinlichkeit höchstens $C z^{-4}$ für hinreichend kleines $c_0$. Ersetzen wir $F$ unter null durch eine beschränkte Fortsetzung und lassen das Stoppen weg, kostet dies höchstens $Cz^{-4}$. Der Binomialvergleich wie in (4) ergibt daher

$$
 |F(z+a)-F(z-b)|\le C\sqrt{\log z}/z .
$$

Mit der Harmonie folgt dieselbe Schranke für die Änderung von $F$ unter jedem der Schritte $\pm a,\pm b$, da Verschiebung des Ausgangspunktes um eine beschränkte Zahl die Schranke nur um einen konstanten Faktor verändert.

Bei $\tau_+\le z/(2A)$ lässt sich $z-H_+$ aus $z$ mit $\tau_+$ solchen Schritten erreichen, stets oberhalb von $z/2$. Bei größeren Zeiten benutzt man nur die Beschränktheit von $F$ an den beiden Endpunkten. Mit (8) ergibt sich

$$
 \mathbb E|F(z)-F(z-H_+)|
 \le C\frac{\sqrt{\log z}}z\sqrt z + C/\sqrt z .
$$

Dies beweist (14) nach (13), weil die lineare Funktion in (13) genau eins ergibt.

Für die zeitabhängigen Steigungen seien $Z_m=z+S_m$ und $\theta=\inf\{m:Z_m\le D\}$ für festes $D>2A+1$. Oberhalb von $D$ erfüllen beide Steigungen die gewöhnliche Mittelungsrekursion, bei $d_h'$ mit Reduktion der verbleibenden Zeit. Durch Stoppen bei $\theta$ oder $h$ und die lokale Abschätzung aus (12) folgt für $z>D$

$$
 |d_h'(z)-C_p'(z)|
 \le \mathbb E[|1-C_p'(Z_h)|\mathbf1_{\{\theta>h\}}]
 + C_D\mathbb E[\mathbf1_{\{\theta\le h\}}(1+h-\theta)^{-1/2}],       \tag{15}
$$

wobei der zweite Integrand außerhalb des Ereignisses null bedeutet.

Bei $h<c_0 z^2/\log z$ und großem $z$ bleibt $Z$ bis $h$ oberhalb von $z/2$, bis auf Wahrscheinlichkeit $O(z^{-4})$ nach Verkleinerung von $c_0$. Damit liefert (14) die verlangte Schranke. Andernfalls liegt jede einzelne Masse von $Z_h$ nach (7) unter $C\sqrt{\log z}/z$. Für den ersten Term von (15) kann man für $Z_h\ge z$ die Schranke aus (14) verwenden. Im Intervall $[0,z]$ verwenden wir die stärkere, gerade bewiesene Form $C\sqrt{\log(2+w)}/\sqrt{1+w}$ von (14) am Punkt $w$. Deren Summe auf dem Gitter der möglichen Werte mit Schrittweite $a+b$ beträgt höchstens $C\sqrt{z\log z}$. Somit ist der erste Term $O(\log z/\sqrt z)$. Im zweiten genügt für $\theta\le h-z$ schon die Schranke $1/\sqrt z$. Bei $h-z<\theta\le h$ liegen nach dem Stopp höchstens $\lceil z\rceil$ unabhängige Inkremente. Bis auf Wahrscheinlichkeit $O(z^{-4})$ liegt $Z_h$ dann in einem Intervall um $D$ der Länge $C\sqrt{z\log z}$, durch Hoeffding bedingt auf den Stopp. Die unbedingte Wahrscheinlichkeit dieses Intervalls ist nach der eben verwendeten Massenschranke $O(\log z/\sqrt z)$. Das zeigt die zweite Zeile von (2).

Zum Abschluss bleibt die positive untere Schranke auf beschränkten Intervallen. Aus (13) genügt eine gleichmäßig positive Wahrscheinlichkeit für einen absteigenden Leiterwert in $(z-a,z]$, denn $H_+=a$ hat Wahrscheinlichkeit mindestens $\kappa$. Für $0\le z<a$ genügt $L_0$. Sonst sei $m=\lceil z/b\rceil$ und $k=\lceil(mb-z)/a\rceil$. Ein Wort aus $k$ positiven und dann $m$ negativen Schritten endet auf einem schwach neuen Tief bei $-(mb-ka)$ mit $mb-ka\in(z-a,z]$. Für $z$ in einem festen beschränkten Intervall ist die Länge beschränkt, seine Wahrscheinlichkeit also von unten beschränkt. Damit ist $C_p'$ dort gleichmäßig positiv. Die lokale Konvergenz liefert dies auch für große $h$. Bei den übrigen endlich vielen $h$ verwendet man $d_h'(z)\ge p^h$ auf $z\ge0$ aus dem immer positiven Erfolgszweig. Das beweist (2) und das Lemma. $\square$

**Kontrolle.** [leiter.py](leiter.py) prüft (11) und (12) in 1602 exakten Vergleichen mit der unmittelbaren Austauschrekursion für sieben Verhältnisse der Schrittlängen. Das prüft die endlichen Identitäten, nicht die asymptotischen Abschätzungen.
