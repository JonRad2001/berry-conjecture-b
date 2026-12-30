# Die vollständige Menge der Grenzwerte bei veränderlichem Mittel

OpenAI Codex für Jonathan Radeck, 30.12.2026. **Papierbeweis.** Dieser Text verwendet den linearen Satz und die in [Profil.md](Profil.md) angegebenen Hilfssätze. Die Aussagen über die Variation des Mittels ergänzen dort den Fall eines festen Mittels. Alle verwendeten Wahrscheinlichkeiten gelten für zwei Bernoulli-Arme mit unabhängigen Beta-Prioren.

## 1. Satz

Halte beliebige Folgen $t=t_n,\ \tau=\tau_n$ mit $0<\tau<t$, $n\to\infty$ und $(n+\tau)/t\to0$ fest. Betrachte die Massen $s=t-\tau,t$ und dasselbe anfängliche Mittel $p_n$ bei beiden Armen, wobei $p_n\to p_0\in(0,1)$. Wie in Profil gibt es insgesamt $n+1$ Züge. Setze
$$
     \lambda_n=\sqrt{2n/\pi}\,\tau/t,\qquad
     R_n=\frac{G_n}{\sqrt n\,(1/s-1/t)},\qquad \sigma_0=\sqrt{p_0(1-p_0)}.
$$

Zum festen Mittel $p_0$ betrachte einen zentrierten, auf Varianz eins normierten unabhängigen Summenweg $S$. Definiere die beiden ersten Abstiege
$$
      T=\inf\{j\ge1:S_j\le0\},\qquad
      T^*=\inf\{j\ge1:S_j<0\},\qquad
      l=\mathbb E[-S_T],\quad l^*=\mathbb E[-S_{T^*}].
$$
Es gilt $l^*=l W$ mit $W=1/\Pr(S_T<0)$ aus Profil (3). Nach einer ersten Rückkehr auf null beginnt mit den verbleibenden unabhängigen Schritten derselbe Versuch neu.

**Für $\lambda_n\to0$ ist die Menge der erreichbaren Grenzwerte von $R_n$ bei allen Wahlen $p_n\to p_0$ genau**
$$
          \boxed{\quad
          2\sqrt{2/\pi}\,\sigma_0\, [\,l^2,(l^*)^2\,].
          \quad}                                                     \tag{1}
$$
Insbesondere kann man bei denselben Massenfolgen und $p_0=1/2$ den kleinsten und den viermal so großen größten Grenzwert erreichen. Für irrationales $p_0$ fallen beide Endpunkte zusammen. Für rationales $p_0$ ist das Intervall echt, da ein Wort, das erst alle nötigen Erfolge und dann die Misserfolge enthält, bei der Nennerlänge erstmals auf null zurückkehren kann.

Für $\lambda_n\to z\in(0,\infty)$ gibt es nur den einen Grenzwert
$$
                   \sigma_0\sqrt{2/\pi}\, C_{p_0}(z)/z ,
$$
und für $\lambda_n\to\infty$ den einen Grenzwert $\sigma_0\sqrt{2/\pi}$. Dies folgt aus Profil §§2 bis 3. Dort sind die Fehler gleichmäßig für $p$ in einer kompakten Teilmenge von $(0,1)$. Die Stetigkeit von $C_p(z)$ in beiden Variablen folgt aus der lokal gleichmäßigen Approximation durch die stetigen endlichen Austauschfunktionen $d_h$ nach [Leiter (2)](Leiter.md), integriert ab null. Im Rest des Beweises sei stets $\lambda_n\to0$.

## 2. Ein festes Hindernis

Sei $S^{(n)}$ der unabhängige standardisierte Weg zum Mittel $p_n$. Wähle $r$ in einem kleinen festen Intervall um null so, dass $r$ bei $p_0$ keine mögliche Höhe in positiver endlicher Zeit ist. Setze
$$
      T_r^{(n)}=\inf\{j\ge1:S_j^{(n)}\le r\},
          \qquad l_r=\mathbb E[-S_{T_r}]
$$
mit $T_r$ zum Grenzmittel $p_0$. Dann gilt mit $M_a^{(n)}=\mathbb E[S_a^{(n)}\,;T_r^{(n)}>a]$ und $V_b^{(n)}=\Pr(T_r^{(n)}>b)$
$$
 \begin{split}
   V_b^{(n)}&\le C/\sqrt{b+1},\\
   M_a^{(n)}&\longrightarrow l_r\quad(a,n\to\infty),\\
   \frac1{\sqrt n}\sum_{b=0}^n V_b^{(n)}
          &\longrightarrow 2\sqrt{2/\pi}\,l_r .
 \end{split}                                                         \tag{2}
$$

Die erste Schranke ist die Stoppabschätzung [Linear (9)](Linear.md) ohne Drift mit unterer Schranke $-|r|$. Insbesondere sind die Stoppzeiten fast sicher endlich. Die Endhöhen beim Stopp sind gleichmäßig beschränkt. An jeder festen Zeit konvergieren die Wahrscheinlichkeiten und Höhen durch endliche Summation, da der Grenzweg die Schranke nicht exakt trifft. Stoppen bei $T_r^{(n)}\wedge a$ gibt die zweite Zeile durch gleichmäßige Abschätzung des abgeschnittenen Rests.

Für die dritte Zeile fixiere $w>0$ und wähle $z_n>0$ mit
$$
    \log\mathbb E e^{-z_n S_1^{(n)}}=w/n .
$$
Die linke Seite wächst für positives Argument strikt ab null. Nach Taylor gilt $z_n\sim\sqrt{2w/n}$ gleichmäßig im kompakten Mittelbereich. Das Exponentialmartingal $e^{-z_n S_j^{(n)}-wj/n}$ liefert beim Stopp
$$
        \mathbb E e^{-z_n S_{T_r^{(n)}}^{(n)}-wT_r^{(n)}/n}=1 .
$$
Auf dem ungestoppten Rest ist der Betrag durch $e^{-z_n r-wj/n}$ beschränkt, der Grenzübergang ist daher erlaubt. Entwickeln im beschränkten Endwert ergibt
$$
 \sqrt n\,(1-\mathbb E e^{-wT_r^{(n)}/n})\longrightarrow \sqrt{2w}\,l_r .
$$
Hierfür benutzt man wie in der zweiten Zeile den gleichmäßig abschneidbaren Endwert. Damit folgt
$$
 \frac1{\sqrt n}\sum_{b\ge0}e^{-wb/n}V_b^{(n)}
       \longrightarrow \sqrt{2/w}\,l_r
       =\int_0^\infty e^{-wx}\sqrt{2/\pi}\,l_r x^{-1/2}\,dx .
$$
Zur Rechtfertigung des Abschneidens bei $n$ versehe die Maße an $x=b/n$ zuerst mit dem zusätzlichen Gewicht $e^{-x}$ und bilde sie durch $y=e^{-x}$ nach $[0,1]$ ab. Die obige Formel bei $w=1,2,\ldots$ liefert Konvergenz der Gesamtmassen und sämtlicher polynomialer Momente. Durch gleichmäßige Approximation gilt sie für alle stetigen Funktionen. Der Grenzwert hat kein Atom bei $e^{-1}$. Die beschränkte Funktion $\mathbf1_{\{y\ge e^{-1}\}}/y$, bei null mit Wert null, lässt sich deshalb mit beliebig kleinem Unterschied der Grenzintegrale durch stetige Funktionen einschließen. Das liefert die letzte Zeile von (2).

## 3. Die Einschließung der aktiven Menge

Wir wenden Profil §§5 bis 7 mit einer Änderung an. Die frühe Trennung bei festem $p$ ersetzen wir durch zwei feste Schranken $r=\delta$ und $r=-\delta$, wobei $\delta>0$ beliebig klein und beide Werte beim Grenzmittel unerreichbar sind. Wir verlangen zusätzlich $\delta<D_1$ aus der dortigen Rekordbedingung. Die Abschätzungen in Profil §5 gelten gleichmäßig, da die Schrittgrößen, Varianzen und die Wahrscheinlichkeit für die sofortige große Abnahme für $p_n$ im kompakten Bereich dieselben Schranken zulassen.

Wir arbeiten mit $a+b=n$, $a,b\ge\varepsilon n$ und $s'=t-d,\ 0<d\le\tau$ wie in Profil §6. Bezeichne mit $E_r$ das Produkt der beiden Forderungen, auf dem jeweiligen unabhängigen Stapel bis $a$ bzw. $b$ stets strikt oberhalb von $r$ zu bleiben. Unter $E_{-\delta}$ ist die Rekordbedingung auf beiden Stapeln automatisch erfüllt. Ebenso erfüllt jedes aktive Blatt die beiden Rekordbedingungen nach Linear §3.1. Die Abschätzung (5) in Profil beseitigt also auf der Vereinigung dieser Ereignisse die späten Rückkehrfälle mit genau denselben Kosten wie dort. Auch der Wechsel zum unabhängigen Maß und das Abschneiden der Klassen sind unverändert zulässig.

Außerhalb der so entfernten Fälle sind die beiden Stapelhöhen an allen späten Indizes gemäß Profil (9) groß und positiv. Wir behaupten
$$
                        \mathbf1_{E_{\delta}}\le w_{ab}
                                            \le\mathbf1_{E_{-\delta}} .
$$

Die untere Schranke folgt an beiden Achsen aus Profil (10) und Linear (2). Für die frühen Indizes genügt eine feste Toleranz hinreichend klein gegenüber $\delta$, für die späten die Bedingung Profil (9). Die Gewichte im Rechteck sind dann eins.

Für die obere Schranke betrachte den ausgewählten Weg zu einem aktiven Blatt. Beim ersten Schritt unter beiden Stapeln, der einen frühen Index auf eine Höhe höchstens $-\delta$ bringt, ist die andere Höhe zunächst nur größer als $-\delta$. **Es genügt hier nicht**, die strikte Ungleichung ohne Abstand zu verwenden. Für festes $J$ liegen aber alle frühen Höhen beider Stapel in einer endlichen, bei $n\to\infty$ konvergierenden Liste. Da $-\delta$ im Grenzfall nicht auftritt, sind die zwei Seiten des Schnitts für alle großen $n$ durch einen festen positiven Abstand getrennt. Dies schließt den Schritt durch Profil (10) mit einer entsprechend kleinen festen Toleranz in Linear (2) aus. Ist der andere Index schon spät, ist seine Höhe durch Profil (9) groß genug zum selben Ausschluss. Der Anfangswert null liegt auf der zugelassenen Seite. Somit kann weder ein erster noch ein zweiter Stapel die untere Schranke verletzen.

Nach Entfernung der Rückkehrfälle ist $X_a>0$. Deshalb dürfen wir die Einschließung mit der Endhöhe multiplizieren. In den unabhängigen Produkterwartungen dürfen danach die entfernten Fälle mit einem Fehler $o(n^{-1/2})$ wieder eingesetzt werden, in derselben Reihenfolge der Grenzübergänge wie in Profil §6. Die Summen über die beiden Randstreifen der Blätter kosten $O(\sqrt{\varepsilon n}+1)$ nach den Schranken aus Profil §7 und (2). Für die Absolutbeträge auf $E_{-\delta}$ benutzt man zusätzlich $S_a^{(n)}>-\delta$ und die beschränkte positive Erwartung aus der Stoppgleichung.

Damit liegt jeder Teilfolgengrenzwert von
$$
        -\frac{t^2}{\sigma(p_n)\sqrt n}\,\partial_{s'}G_n
$$
zwischen $2\sqrt{2/\pi}\,l_{\delta}^2$ und $2\sqrt{2/\pi}\,l_{-\delta}^2$ nach (2) und der Summation von Profil §7. Die Aussage gilt gleichmäßig über die differenzierbaren Teilintervalle in $d$. Die dort beschriebene Integration ist zulässig und $s/t\to1$. Nimmt man $\delta\downarrow0$ unter Vermeidung der abzählbar vielen möglichen Höhen, so konvergieren die beiden Stoppzeiten am festen Grenzmittel fast sicher gegen $T$ und $T^*$. Die Endhöhen sind gleichmäßig beschränkt. Daraus folgt die behauptete Einschließung in (1).

## 4. Erreichen sämtlicher Werte

Für ein festes irrationales $p$ liefert Profil (1), (4) den Grenzwert $2\sqrt{2/\pi}\,\sigma(p)\ell_-(p)^2$ an denselben Massenfolgen. Für irrationale $p$ oberhalb von $p_0$ mit $p\downarrow p_0$ geht $\ell_-(p)$ gegen $l$. Unterhalb, mit $p\uparrow p_0$, geht es gegen $l^*$. Denn bei endlicher Wortlänge werden Nullhöhen des Grenzweges auf der ersten Seite negativ und auf der zweiten positiv. Die übrigen Vorzeichen bleiben für dieses feste Wort schließlich unverändert. Die Stoppzeit kann gleichmäßig abgeschnitten werden wie in (2). Dies beweist die beiden einseitigen Grenzwerte ohne Vertauschung unbegründeter Grenzübergänge.

Wähle nun auf jeder Seite eine solche Folge irrationaler Mittel. Für ihr $k$-tes Glied auf beiden Seiten wähle eine gemeinsame Schwelle $n_k$, ab der die beiden Werte von $R_n$ auf $1/k$ genau an ihren jeweiligen Grenzwerten liegen. Man kann $n_k$ strikt wachsend wählen. Auf $n_k\le n<n_{k+1}$ sind damit zwei Mittel gegeben, die die beiden Endpunkte in der Grenze erreichen. Für jedes dazwischenliegende Ziel wähle in demselben Mittelintervall ein Mittel, das die entsprechende konvexe Kombination der **tatsächlichen** Endwerte trifft. Dies ist möglich, weil die endliche Bellman-Rekursion stetig in $p$ ist. Damit ist das ganze Intervall verwirklicht. $\square$
